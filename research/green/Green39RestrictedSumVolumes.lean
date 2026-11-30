import Green39RestrictedSumGenerators

/-! # Plünnecke bounds for the size of a short description and the set it describes -/

open Finset Green39RestrictedSumGenerators
open scoped Pointwise Classical

namespace Green39RestrictedSumVolumes

variable {G : Type*} [AddCommGroup G]

theorem sum_in (U T : Finset G) (sub : U⊆T) : U.sum id ∈ U.card • T := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U miss ih =>
    have lt := (insert_subset_iff.mp sub)
    rw [sum_insert miss,card_insert_of_notMem miss,succ_nsmul',id_eq]
    exact Finset.mem_add.mpr ⟨a,lt.1,_,ih lt.2,rfl⟩

theorem padded {X T : Finset G} (inc : X⊆T) (zero : 0∈T) (r : ℕ) : sums r X⊆r • T := by
  intro z hz
  obtain ⟨U,sub,sz,rfl⟩ := mem_sums.mp hz
  exact Finset.nsmul_subset_nsmul_right zero sz (sum_in U T (sub.trans inc))

theorem count {X T : Finset G} {r : ℕ} (inc : X⊆T) (ok : unique r X) :
    X.card.choose r ≤ (r • T).card := by
  rw [←card_powersetCard]
  apply card_le_card_of_injOn (fun U : Finset G => U.sum id)
  · intro U hu
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hu
    change U.sum id ∈ r • T
    simpa only [sz] using sum_in U T (sub.trans inc)
  · intro U hu V hv eq
    obtain ⟨us,uc⟩ := mem_powersetCard.mp hu
    obtain ⟨vs,vc⟩ := mem_powersetCard.mp hv
    exact ok U us V vs uc.le vc.le eq

theorem lift_bound {a b c j : ℕ} (cp : 0<c)
    (bound : (a : ℚ≥0) ≤ (b/(c:ℚ≥0))^j*c) : (a:ℝ) ≤ (b/(c:ℝ))^j*c := by
  have pos : (0 : ℚ≥0)<c := by exact_mod_cast cp
  have real_pos : (0:ℝ)<c := by exact_mod_cast cp
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos pos _)] at bound
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (pow_pos real_pos _)]
  exact_mod_cast bound

theorem volume (T S : Finset G) (zero : 0∈T) (pos : S.Nonempty) {r : ℕ} (rp : 0<r) :
    ∃ X ⊆ T, T ⊆ sums r X - sums (r-1) X ∧
      (X.card.choose r : ℝ) ≤ ((S+T).card/(S.card:ℝ))^r*S.card ∧
      ((sums r X - sums (r-1) X).card:ℝ) ≤ ((S+T).card/(S.card:ℝ))^(2*r-1)*S.card := by
  obtain ⟨X,inc,ok,cov⟩ := encode T rp
  refine ⟨X,inc,cov,?_,?_⟩
  · apply (show (X.card.choose r : ℝ)≤(r • T).card by exact_mod_cast count inc ok).trans
    exact lift_bound (card_pos.mpr pos) (pluennecke_ruzsa_inequality_nsmul_add pos T r)
  · have sub := Finset.sub_subset_sub (padded inc zero r) (padded inc zero (r-1))
    apply (show ((sums r X - sums (r-1) X).card:ℝ) ≤ (r • T - (r-1) • T).card by exact_mod_cast card_le_card sub).trans
    rw [show 2*r-1=r+(r-1) by omega]
    exact lift_bound (card_pos.mpr pos) (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add pos T r (r-1))

#print axioms count
#print axioms volume

end Green39RestrictedSumVolumes
