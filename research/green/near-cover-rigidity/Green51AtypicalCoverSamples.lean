import Green51TotalVariationPrefix
import Green51DeficientMenuBounds

/-! # Near-cover witnesses with atypical full representation histograms -/

open scoped Pointwise

open Finset Real Green51EmptyBinFrontier Green51NearTilingMenus Green51ExactTilingMenus
namespace Green51NearCoverRigidity
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

noncomputable def atypical (menu : Finset (Finset G)) (b : ℕ) (t η : ℝ) :=
  (univ.powersetCard b).filter fun B => ∃ A∈menu,B∈near_samples A b (share t) ∧
    ∃ S : Finset ℕ,η≤|observed B A S-event_mass t S|

noncomputable def fraction (menu : Finset (Finset G)) (b : ℕ) (t η : ℝ) :=
  ((atypical menu b t η).card:ℝ)/((Fintype.card G).choose b:ℝ)

theorem atypical_subset (menu : Finset (Finset G)) {a b : ℕ} (ord : Fintype.card G=b*a)
    (shape : ∀ A∈menu,A.card=a) {t η σ : ℝ} (tp : 0<t) (R : Finset ℕ)
    (tail : 1-event_mass t R+σ≤η) :
    atypical menu b t η⊆R.powerset.biUnion (fun S => families menu b (share t) S (event_mass t S-σ)) := by
  intro B hb
  obtain ⟨A,am,near,S,far⟩ := (mem_filter.mp hb).2
  obtain ⟨Q,qm,fail⟩ := finite_witness tp R S B A tail far
  refine mem_biUnion.mpr ⟨Q,qm,mem_biUnion.mpr ⟨A,am,mem_filter.mpr ⟨near,?_⟩⟩⟩
  have pos : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h := (div_le_iff₀ pos).mp fail
  exact h.trans_eq (by rw [ord,Nat.cast_mul,shape A am];ring)

theorem finite_histogram (menu : Finset (Finset G)) {a b : ℕ} (ap : 0<a) (bp : 0<b)
    (ord : Fintype.card G=b*a) (shape : ∀ A∈menu,A.card=a) {t η σ : ℝ}
    (tp : 0<t) (tu : t≤1) (sp : 0<σ) (R : Finset ℕ) (tail : 1-event_mass t R+σ≤η) :
    distinct_draw (Fintype.card G) b*fraction menu b t η≤
      (2:ℝ)^R.card*menu.card*hit_rate b*exp (b*(1-cost t-2*σ^2)) := by
  have cap : ((atypical menu b t η).card:ℝ)≤∑ S∈R.powerset,((families menu b (share t) S (event_mass t S-σ)).card:ℝ) := by
    exact_mod_cast (card_le_card (atypical_subset menu ord shape tp R tail)).trans card_biUnion_le
  have dk : 0≤distinct_draw (Fintype.card G) b := by unfold distinct_draw;positivity
  unfold fraction
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right cap (by positivity)) dk).trans
  rw [sum_div,mul_sum]
  calc
    _ ≤ ∑ _S∈R.powerset,(menu.card:ℝ)*hit_rate b*exp (b*(1-cost t-2*σ^2)) :=
      sum_le_sum (fun S _ => finite_deviation menu ap bp ord shape tp tu sp S)
    _ = _ := by simp [card_powerset];ring

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.atypical
#print axioms Green51NearCoverRigidity.fraction
#print axioms Green51NearCoverRigidity.atypical_subset
#print axioms Green51NearCoverRigidity.finite_histogram
