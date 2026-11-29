import Green51AffinePlanes

/-! # Partitioning affine columns into bins of odd row parity -/

namespace Green51AffineRows
open Finset
abbrev Cell := Col → ℕ
def atom (c:Col) : Cell := Pi.single c 1
def Cover (w:Cell) := ∀ r:Row,mass w r%2=1
def Packed (w:Cell) (k:ℕ) := ∃ L:List Cell,L.sum=w ∧ L.length=k ∧ ∀ b∈L,Cover b

theorem mass_add (w z:Cell) (r:Row) : mass (w+z) r=mass w r+mass z r := by
  unfold mass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro c _
  by_cases h:hit c r <;> simp [h]

theorem mass_atom (c:Col) (r:Row) : mass (atom c) r=if hit c r then 1 else 0 := by
  unfold mass atom
  rw [sum_eq_single c]
  · simp
  · intro i _ ne
    simp [Pi.single_apply,ne,Ne.symm ne]
  · simp

theorem atom_le {W:Cell} {c:Col} (pos:0<W c) : atom c≤W := by
  intro i
  by_cases e:i=c
  · subst i;simp [atom];omega
  · simp [atom,Pi.single_apply,e]

theorem packed_add {w z:Cell} {k j:ℕ} (a:Packed w k) (b:Packed z j) : Packed (w+z) (k+j) := by
  obtain ⟨X,rfl,rfl,hx⟩ := a
  obtain ⟨Y,rfl,rfl,hy⟩ := b
  exact ⟨X++Y,by simp,by simp,fun q h => (List.mem_append.mp h).elim (hx q) (hy q)⟩

theorem packed_zero : Packed 0 0 := ⟨[],rfl,rfl,by simp⟩
theorem packed_one {w:Cell} (full:Cover w) : Packed w 1 := ⟨[w],by simp,rfl,by simpa⟩

theorem packed_scale {w:Cell} {k:ℕ} (pack:Packed w k) (n:ℕ) : Packed (n • w) (n*k) := by
  induction n with
  | zero => simpa using packed_zero
  | succ n ih => simpa only [succ_nsmul,Nat.succ_mul] using packed_add ih pack

theorem split_atom {R:Cell} (c d:Col) {k:ℕ} (pack:Packed (R+atom (join c d)) k) :
    Packed (R+atom c+atom d) k := by
  obtain ⟨L,sum,len,each⟩ := pack
  let z := join c d
  have get : ∃ W∈L,0<W z := by
    by_contra! miss
    have none : (L.map (fun w:Cell => w z)).sum=0 := by
      apply List.sum_eq_zero_iff.mpr
      intro a ha
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
      exact Nat.eq_zero_of_le_zero (miss w hw)
    have eval (S:List Cell) : S.sum z=(S.map (fun w:Cell => w z)).sum := by
      induction S with
      | nil => rfl
      | cons x xs ih => simp [List.sum_cons,ih]
    have zval := congrFun sum z
    simp [eval,none,z,atom] at zval
  obtain ⟨W,mem,pos⟩ := get
  obtain ⟨X,Y,eq⟩ := List.append_of_mem mem
  let U := W-atom z
  have split : U+atom z=W := tsub_add_cancel_of_le (atom_le pos)
  refine ⟨X++(U+atom c+atom d)::Y,?_,?_,?_⟩
  · rw [eq,List.sum_append,List.sum_cons,←split] at sum
    rw [List.sum_append,List.sum_cons]
    have re : X.sum+U+Y.sum=R := add_right_cancel (show X.sum+U+Y.sum+atom z=R+atom z by
      calc _ = X.sum+(U+atom z+Y.sum) := by abel
           _ = _ := sum)
    rw [←re]
    abel
  · simpa [eq] using len
  · intro B h
    rcases List.mem_append.mp h with first|other
    · exact each B (eq ▸ List.mem_append.mpr (Or.inl first))
    rcases List.mem_cons.mp other with equal|last
    · subst B
      intro r
      have v := each W mem r
      rw [←split,mass_add,mass_atom] at v
      rw [mass_add,mass_add,mass_atom,mass_atom]
      have spec := hit_join c d r
      change hit z r=_ at spec
      rw [spec] at v
      cases h:hit c r <;> cases j:hit d r <;> simp [h,j] at v ⊢ <;> omega
    · exact each B (eq ▸ List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ last)))
end Green51AffineRows

#print axioms Green51AffineRows.Cell
#print axioms Green51AffineRows.atom
#print axioms Green51AffineRows.Cover
#print axioms Green51AffineRows.Packed
#print axioms Green51AffineRows.mass_add
#print axioms Green51AffineRows.mass_atom
#print axioms Green51AffineRows.atom_le
#print axioms Green51AffineRows.packed_add
#print axioms Green51AffineRows.packed_zero
#print axioms Green51AffineRows.packed_one
#print axioms Green51AffineRows.packed_scale
#print axioms Green51AffineRows.split_atom
