import Green53SparseSigningCounts

/-! # Counting successive restrictions on disjoint coordinate layers -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset
open scoped Classical
variable {J : Type*} [Fintype J]

noncomputable def patch (T : Finset J) (x : J → F) (u : T → F) (j : J) : F :=
  if h : j∈T then u ⟨j,h⟩ else x j

theorem patch_injective (T : Finset J) :
    Function.Injective (fun xu : (J → F) × (T → F) =>
      (patch T xu.1 xu.2, fun j:T => xu.1 j.val)) := by
  rintro ⟨x,u⟩ ⟨y,v⟩ eq
  have full : patch T x u=patch T y v := congrArg Prod.fst eq
  have bits : (fun j:T => x j.val)=(fun j:T => y j.val) := congrArg Prod.snd eq
  apply Prod.ext
  · funext j
    by_cases hj : j∈T
    · exact congrFun bits ⟨j,hj⟩
    · simpa [patch,hj] using congrFun full j
  · funext j
    simpa [patch,j.property] using congrFun full j.val

theorem patch_count (T : Finset J) (A B : Finset (J → F)) (D : ℕ)
    (per : ∀ x∈A, 2^T.card ≤ D*(univ.filter fun u : T → F => patch T x u∈B).card) :
    A.card ≤ D*B.card := by
  classical
  let rows := (A ×ˢ (univ : Finset (T → F))).filter fun xu => patch T xu.1 xu.2∈B
  have mass : rows.card=∑ x∈A,(univ.filter fun u : T → F => patch T x u∈B).card := by
    simp only [rows,card_filter,sum_product]
  let f (xu : (J → F) × (T → F)) := (patch T xu.1 xu.2, fun j:T => xu.1 j.val)
  have inject := patch_injective T
  have bound : rows.card≤(B ×ˢ (univ : Finset (T → F))).card := by
    apply card_le_card_of_injOn f _ inject.injOn
    intro xu h
    exact mem_product.mpr ⟨(mem_filter.mp h).2,mem_univ _⟩
  simp only [card_product,card_univ,Fintype.card_fun,Fintype.card_coe,show Fintype.card F=2 by decide] at bound
  apply Nat.le_of_mul_le_mul_right (c:=2^T.card) _ (by positivity)
  calc
    _ = ∑ _x∈A,2^T.card := by simp
    _ ≤ ∑ x∈A,D*(univ.filter fun u : T → F => patch T x u∈B).card := sum_le_sum per
    _ = D*rows.card := by rw [mass,mul_sum]
    _ ≤ _ := (Nat.mul_le_mul_left _ bound).trans_eq (by ring)
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.patch
#print axioms Green53SparseFrameReadings.patch_injective
#print axioms Green53SparseFrameReadings.patch_count
