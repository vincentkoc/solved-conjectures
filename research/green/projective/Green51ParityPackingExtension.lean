import Green51StarLinePacking

/-! # Extending a packing across columns of even residual parity -/

namespace Green51AffineRows
open Finset
theorem packed_parity {w:Cell} {k:ℕ} (p:Packed w k) (r:Row) : mass w r%2=k%2 := by
  obtain ⟨L,rfl,rfl,each⟩ := p
  induction L with
  | nil => simp [mass]
  | cons x xs ih =>
    have a := each x (List.mem_cons_self)
    have b := ih (fun y h => each y (List.mem_cons_of_mem _ h))
    have c := a r
    rw [List.sum_cons,mass_add,List.length_cons]
    omega

theorem pad {w z:Cell} {k:ℕ} (p:Packed w k) (pos:0<k) (even:∀ r,mass z r%2=0) :
    Packed (w+z) k := by
  obtain ⟨L,s,rfl,each⟩ := p
  cases L with
  | nil => simp at pos
  | cons x xs =>
    refine ⟨(x+z)::xs,?_,rfl,?_⟩
    · rw [List.sum_cons] at s ⊢
      rw [←s]
      abel
    · intro y h
      rcases List.mem_cons.mp h with rfl|tail
      · intro r
        rw [mass_add]
        have h := each x List.mem_cons_self r
        have e := even r
        omega
      · exact each y (List.mem_cons_of_mem _ tail)

theorem extend_packing {w b:Cell} {k:ℕ} (sub:b≤w) (odd:∀ r,mass w r%2=1)
    (p:Packed b k) (ko:k%2=1) : Packed w k := by
  have split : b+(w-b)=w := add_tsub_cancel_of_le sub
  have h := pad p (show 0<k by omega) (z:=w-b) (fun r => by
    have s := congrArg (fun v => mass v r) split
    change mass (b+(w-b)) r=mass w r at s
    rw [mass_add] at s
    have b' := packed_parity p r
    have w' := odd r
    omega)
  rwa [split] at h

theorem tiles_spec (t:ℕ) : tiles t%2=t%2 ∧ tiles t+2*((t+2)/3)=3*t := by
  unfold tiles;split_ifs <;> omega

theorem full_cell (w:Cell) : (w 1) • atom 1 ≤ w := by
  intro c
  by_cases e:c=1
  · subst c;simp [atom]
  · simp [atom,Pi.single_apply,e,Ne.symm e]
end Green51AffineRows

#print axioms Green51AffineRows.packed_parity
#print axioms Green51AffineRows.pad
#print axioms Green51AffineRows.extend_packing
#print axioms Green51AffineRows.tiles_spec
#print axioms Green51AffineRows.full_cell
