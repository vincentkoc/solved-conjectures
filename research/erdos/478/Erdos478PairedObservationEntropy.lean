import Erdos478FiniteWeightedInformation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Entropy observed in two marginals with bounded joint fibres -/
namespace Erdos478.WeightedInformation.Law
open Finset Real
noncomputable section
variable {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z]

/-- The missing information costs at most the logarithm of the largest joint fibre. -/
theorem bounded_pair (P : Law X) (f : X → Y) (g : X → Z) {l : ℕ} (hl : 0 < l)
    (fibres : ∀ y z,(P.support.filter fun x => f x=y ∧ g x=z).card≤l) :
    P.sourceEntropy≤P.entropy f+P.entropy g+log l := by
  classical
  let pair (x : X) := (f x,g x)
  let A := P.support.image f
  let B := P.support.image g
  let W (t : Y × Z) := P.mass f t.1 * P.mass g t.2
  have posF (x : X) (hx : x∈P.support) := (P.positive x hx).trans_le (P.mass_ge f hx)
  have posG (x : X) (hx : x∈P.support) := (P.positive x hx).trans_le (P.mass_ge g hx)
  have posW (t : Y × Z) (ht : t∈A ×ˢ B) : 0≤W t := by
    obtain ⟨a,ha,ea⟩ := mem_image.mp (mem_product.mp ht).1
    obtain ⟨b,hb,eb⟩ := mem_image.mp (mem_product.mp ht).2
    exact mul_nonneg (ea ▸ (posF a ha).le) (eb ▸ (posG b hb).le)
  have maps (x : X) (hx : x∈P.support) : pair x∈A ×ˢ B :=
    mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩
  have mass : ∑ t∈A ×ˢ B,W t=1 := by
    rw [sum_product]
    simp only [W,←mul_sum,B,P.mass_total,mul_one,A]
  have budget : ∑ x∈P.support,W (pair x)≤l := by
    rw [←sum_fiberwise_of_maps_to maps]
    calc
      _ = ∑ t∈A ×ˢ B,((P.support.filter fun x => pair x=t).card:ℝ)*W t := by
        apply sum_congr rfl
        intro t _
        calc _ = ∑ _x∈P.support.filter (fun x => pair x=t),W t :=
               sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
             _ = _ := by simp [nsmul_eq_mul]
      _ ≤ ∑ t∈A ×ˢ B,(l:ℝ)*W t := by
        refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right ?_ (posW t ht)
        exact_mod_cast (show (P.support.filter fun x => pair x=t).card≤l by
          obtain ⟨y,z⟩ := t
          simpa only [pair,Prod.mk.injEq] using (fibres y z))
      _ = _ := by rw [←mul_sum,mass,mul_one]
  have pl : (0:ℝ)<l := by exact_mod_cast hl
  have bound := P.subprobability_bound (fun x => W (pair x)/l)
    (fun x hx => div_pos (mul_pos (posF x hx) (posG x hx)) pl) (by
      rw [←sum_div,div_le_one pl];exact budget)
  rw [←P.mean_const (log l),entropy,entropy,←P.mean_add,←P.mean_add]
  exact bound.trans (P.mean_mono fun x hx => by
    dsimp only [W,pair,info]
    rw [log_div (mul_pos (posF x hx) (posG x hx)).ne' pl.ne',
      log_mul (posF x hx).ne' (posG x hx).ne']
    linarith)

#print axioms bounded_pair
end
end Erdos478.WeightedInformation.Law
