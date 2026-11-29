import Erdos478UpperPrimeWindowEnvelope

/-! # Summing a finite family of exceptional prime bounds over all sufficiently fine scales -/
namespace Erdos478.LogFarey
open Finset Real AnchorQuotients
open scoped Classical
noncomputable section

private theorem tail_sum (J : Finset ℕ) {m : ℕ} (low : ∀ k∈J,m≤k) :
    ∑ k∈J,(1/(2:ℝ))^k≤2*(1/(2:ℝ))^m := by
  let T := J.image (fun k => k-m)
  have bij : Set.InjOn (fun k : ℕ => k-m) J := by
    intro a ha b hb e
    change a-m=b-m at e
    have x := low _ ha
    have y := low _ hb
    omega
  have all : ∑ j∈T,(1/(2:ℝ))^j≤2 := by
    calc _≤∑' j : ℕ,(1/(2:ℝ))^j := hasSum_geometric_two.summable.sum_le_tsum T (fun _ _ => by positivity)
         _=2 := tsum_geometric_two
  calc ∑ k∈J,(1/(2:ℝ))^k=∑ k∈J,(1/(2:ℝ))^m*(1/(2:ℝ))^(k-m) := by
         apply sum_congr rfl
         intro k hk
         rw [←pow_add,Nat.add_sub_of_le (low k hk)]
       _=(1/(2:ℝ))^m*∑ j∈T,(1/(2:ℝ))^j := by rw [mul_sum,sum_image bij]
       _≤_ := by simpa only [mul_comm (2:ℝ)] using mul_le_mul_of_nonneg_left all (by positivity : 0≤(1/(2:ℝ))^m)

theorem union_of_scales (S : Finset ℕ) (level : ℕ → ℕ) {m : ℕ} {L C : ℝ}
    (low : ∀ p∈S,m≤level p) (nonneg : 0≤C)
    (cap : ∀ k∈S.image level,((S.filter fun p => level p=k).card:ℝ)*L≤C*(1/2:ℝ)^k) :
    (S.card:ℝ)*L≤C*(2*(1/2:ℝ)^m) := by
  let J := S.image level
  have terms : ∀ k∈J,m≤k := by
    intro k hk
    obtain ⟨p,mem,rfl⟩ := mem_image.mp hk
    exact low p mem
  have sz : (S.card:ℝ)=∑ k∈J,((S.filter fun p => level p=k).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_image level S
  rw [sz,sum_mul]
  exact (sum_le_sum cap).trans ((mul_sum J (fun k => (1/2:ℝ)^k) C).ge.trans (mul_le_mul_of_nonneg_left (tail_sum J terms) nonneg))

#print axioms union_of_scales
end
end Erdos478.LogFarey
