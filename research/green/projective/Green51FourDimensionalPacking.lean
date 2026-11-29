import Green51TerminalPlanePackings

/-! # Splitting affine columns and recovering projective width -/

namespace Green51AffineRows
open Finset

theorem split_two {w:Cell} {c d:Col} (ne:c≠d) (hc:0<w c) (hd:0<w d) :
    ∃ R:Cell,R+atom c+atom d=w := by
  have sub : atom c+atom d≤w := by
    intro i
    by_cases a:i=c <;> by_cases b:i=d <;>
      simp_all [Pi.add_apply,atom,Pi.single_apply] <;> omega
  exact ⟨w-(atom c+atom d),by rw [add_assoc,tsub_add_cancel_of_le sub]⟩

theorem overlap_step (R:Cell) (c d:Col) (r:Row) :
    mass (R+atom (join c d)) r+(if hit c r && hit d r then 2 else 0)=mass (R+atom c+atom d) r := by
  simp only [mass_add,mass_atom,hit_join]
  cases h:hit c r <;> cases e:hit d r <;> simp [*] <;> omega

theorem mass_min_point (w:Cell) : ∃ r,mass w r=floorMass w := by
  obtain ⟨r,_,e⟩ := exists_mem_eq_inf' univ_nonempty (mass w)
  exact ⟨r,e.symm⟩

theorem compress_min {R:Cell} {c d:Col} (odd:∀ r,mass (R+atom c+atom d) r%2=1)
    (disj:∀ r,mass (R+atom c+atom d) r=floorMass (R+atom c+atom d) → ¬(hit c r=true ∧ hit d r=true)) :
    floorMass (R+atom (join c d))=floorMass (R+atom c+atom d) ∧
    ∀ r,mass (R+atom (join c d)) r%2=1 := by
  obtain ⟨r,hr⟩ := mass_min_point (R+atom c+atom d)
  have origin := odd r
  rw [hr] at origin
  have fixed := overlap_step R c d r
  have no := disj r hr
  have n : (hit c r && hit d r)=false := by simpa using no
  rw [n,hr] at fixed
  simp only [Bool.false_eq_true,if_false,add_zero] at fixed
  refine ⟨le_antisymm ((inf'_le _ (mem_univ r)).trans_eq fixed) (le_inf' _ _ ?_),?_⟩
  · intro s _
    have step := overlap_step R c d s
    have lower : floorMass (R+atom c+atom d) ≤ mass (R+atom c+atom d) s := inf'_le _ (mem_univ s)
    have po := odd s
    by_cases both:(hit c s && hit d s)=true
    · have diff : mass (R+atom c+atom d) s≠floorMass (R+atom c+atom d) :=
        fun eq => disj s eq (by simpa using both)
      rw [if_pos both] at step
      omega
    · rw [if_neg both] at step
      omega
  · intro s
    have step := overlap_step R c d s
    have po := odd s
    split at step <;> omega

theorem cell_size (R:Cell) (c:Col) : (∑ i,(R+atom c) i)=(∑ i,R i)+1 := by
  simp [Pi.add_apply,sum_add_distrib,atom,Pi.single_apply]

theorem normalizes (w:Cell) (odd:∀ r,mass w r%2=1) : Normal w := by
  generalize size:(∑ c,w c)=n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases stop:stuck w
    · exact terminal stop odd
    · unfold stuck at stop
      push_neg at stop
      obtain ⟨c,d,_,_,ne,hc,hd,sep⟩ := stop
      obtain ⟨R,eq⟩ := split_two ne hc hd
      subst w
      have disj (r) (h:mass (R+atom c+atom d) r=floorMass (R+atom c+atom d)) :
          ¬(hit c r=true ∧ hit d r=true) := by
        rintro ⟨x,y⟩
        exact sep r h x y
      obtain ⟨same,od⟩ := compress_min odd disj
      have lt : (∑ i,(R+atom (join c d)) i)<n := by
        rw [cell_size,cell_size] at size
        rw [cell_size]
        omega
      obtain ⟨a,t,lo,pack⟩ := ih _ lt _ od rfl
      exact ⟨a,t,same ▸ lo,split_atom c d pack⟩

theorem folded_width (w:Cell) (odd:∀ r,mass w r%2=1) :
    ∃ k:ℕ,Packed w k ∧ k%2=1 ∧ floorMass w≤k+2*((floorMass w/3+2)/3) := by
  obtain ⟨a,t,lo,p⟩ := normalizes w odd
  have spec := tiles_spec t
  have par := (packed_parity p 0).symm.trans (odd 0)
  exact ⟨_,p,par,by rw [lo];omega⟩
end Green51AffineRows

#print axioms Green51AffineRows.split_two
#print axioms Green51AffineRows.overlap_step
#print axioms Green51AffineRows.mass_min_point
#print axioms Green51AffineRows.compress_min
#print axioms Green51AffineRows.cell_size
#print axioms Green51AffineRows.normalizes
#print axioms Green51AffineRows.folded_width
