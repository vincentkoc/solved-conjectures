import Green39ErodedIntervalGrowth

/-! # Successive interval dilations and the loss per end -/

open Finset
open scoped Pointwise

namespace Green39NestedDilation

open Green39ProgressionErosion

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem compose (d : G) {n : ℕ} (np : 0<n) (h : ℕ) :
    interval d n+interval d (h+1)=interval d (n+h) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    exact mem_image.mpr ⟨i+j,mem_range.mpr (by omega),add_nsmul ..⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have a := mem_range.mp hi
    let v := min i (n-1)
    have vi : v ≤ i := min_le_left ..
    have vn : v<n := (min_le_right ..).trans_lt (by omega)
    have dif : i-v≤h := by dsimp [v];omega
    exact mem_add.mpr ⟨v • d,mem_image.mpr ⟨v,mem_range.mpr vn,rfl⟩,
      (i-v) • d,mem_image.mpr ⟨i-v,mem_range.mpr (by omega),rfl⟩,by rw [←add_nsmul,Nat.add_sub_of_le vi]⟩

/-- Shortening a dilation by h deletes at least h points per end of the longer dilation. -/
theorem loss (T : Finset G) (d : G) {n : ℕ} (np : 0<n) (h : ℕ) :
    (T+interval d n).card+(ends (T+interval d (n+h)) d).card*h ≤ (T+interval d (n+h)).card := by
  let S := T+interval d n
  have assoc : S+interval d (h+1)=T+interval d (n+h) := by dsimp [S];rw [add_assoc,compose d np h]
  have eq := Green39ProgressionErosion.card S d (h+1)
  rw [assoc,Nat.add_sub_cancel] at eq
  have le := card_le_card (Green39ProgressionErosion.subset S d (Nat.zero_lt_succ h))
  rw [assoc] at le
  exact (Nat.add_le_add_right le _).trans_eq eq

#print axioms compose
#print axioms loss

end Green39NestedDilation
