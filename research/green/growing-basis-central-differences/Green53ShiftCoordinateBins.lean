import Green53ExceptionalShiftPins

/-! # Finding many common zero bits in one predetermined coordinate class -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53GrowingShiftPairs

def bin_index {n M : ℕ} [NeZero M] (j : Fin n) : Fin M :=
  ⟨j.val%M,Nat.mod_lt _ (NeZero.pos _)⟩

def shift_bin (n : ℕ) {M : ℕ} [NeZero M] (a : Fin M) := univ.filter fun j : Fin n => bin_index j=a

theorem bin_size (n : ℕ) {M : ℕ} [NeZero M] (a : Fin M) :
    (shift_bin n a).card ≤ n/M+1 := by
  let f (j : Fin n) : Fin (n/M+1) := ⟨j.val/M,Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le)⟩
  have h : (shift_bin n a).card ≤ (univ : Finset (Fin (n/M+1))).card := by
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    intro j hj k hk same
    have z : j.val%M=k.val%M := congrArg Fin.val ((mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm)
    have u : j.val/M=k.val/M := congrArg Fin.val same
    apply Fin.ext
    have h₁ := Nat.mod_add_div j.val M
    have h₂ := Nat.mod_add_div k.val M
    rw [z,u,h₂] at h₁
    exact h₁.symm
  simpa using h

theorem pin_bin {n M r : ℕ} [NeZero M] (y : Cube n) (many : M*r≤(zeros y).card) :
    ∃ a : Fin M, ∃ P : Finset (Fin n), P⊆zeros y ∧ P⊆shift_bin n a ∧ P.card=r := by
  obtain ⟨a,_,cnt⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to (s:=zeros y) (t:=univ)
    (f:=bin_index (M:=M)) (n:=r) (fun _ _ => mem_univ _) univ_nonempty (by simpa using many)
  obtain ⟨P,inc,size⟩ := exists_subset_card_eq cnt
  exact ⟨a,P,fun j hj => (mem_filter.mp (inc hj)).1,
    fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (inc hj)).2⟩,size⟩

end Green53GrowingShiftPairs

#print axioms Green53GrowingShiftPairs.bin_index
#print axioms Green53GrowingShiftPairs.shift_bin
#print axioms Green53GrowingShiftPairs.bin_size
#print axioms Green53GrowingShiftPairs.pin_bin
