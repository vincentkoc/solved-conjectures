import Green53MedianParityCodimensions
import Green53MedianBlockingRate

/-! # Typical maximum coset dimensions at the median -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps
namespace Green53MedianAffineBlocking
open scoped Classical

theorem fail_mono {K n : ℕ} {P A : (Fin K → Frame n) → Prop} (h : ∀ b,P b → A b) :
    fail_share K n A≤fail_share K n P := by
  classical
  unfold fail_share
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show (univ.filter fun b => ¬A b)⊆(univ.filter fun b => ¬P b) from
    fun x hx => mem_filter.mpr ⟨mem_univ _,fun ok => (mem_filter.mp hx).2 (h x ok)⟩)

theorem transfer_limit {K d : ℕ} (A : (n : ℕ) → (Fin K → Frame n) → Prop)
    (rate : loss_rate K d<1)
    (impl : ∀ᶠ n in atTop,∀ b,exact_caps b ∧ all_columns b d → A n b) :
    Tendsto (fun n => fail_share K n (A n)) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall (fun n => by unfold fail_share; positivity)) _
    (combined_limit K d rate)
  filter_upwards [impl] with n hn
  exact fail_mono hn

theorem five_or_six {K : ℕ} (which : K=5 ∨ K=6) :
    Tendsto (fun n => fail_share K n (fun b => ∀ (c : Fin K → Cube n) (T : Finset (Cube n)),
      2*T.card<2^(n/4) → double_dimension b c T=if n%2=0 then n-3 else n-1)) atTop (𝓝 0) := by
  apply transfer_limit (d:=2)
  · rcases which with rfl|rfl <;> norm_num [loss_rate]
  filter_upwards [eventually_ge_atTop 24] with n hn b test c T small
  exact odd_or_five which hn test c T small

theorem one_or_two {K : ℕ} (which : K=1 ∨ K=2) :
    Tendsto (fun n => fail_share K n (fun b => ∀ (c : Fin K → Cube n) (T : Finset (Cube n)),
      2*T.card<2^(n/4) → double_dimension b c T=if n%2=0 then n-2 else n-1)) atTop (𝓝 0) := by
  apply transfer_limit (d:=0)
  · rcases which with rfl|rfl <;> norm_num [loss_rate]
  filter_upwards [eventually_ge_atTop 6] with n hn b test c T small
  split_ifs with even
  · exact small_even (by omega) (by omega) hn even test.1 c T small
  · exact odd_dimension (by omega) (by omega) (by omega) test.1 c T small

theorem odd_law (K : ℕ) (pos : 0<K) :
    Tendsto (fun n => fail_share K n (fun b => n%2=1 → ∀ (c : Fin K → Cube n) (T : Finset (Cube n)),
      2*T.card<2^(n/4) → double_dimension b c T=n-1)) atTop (𝓝 0) := by
  apply transfer_limit (d:=0)
  · simp [loss_rate,Nat.ne_of_gt pos]
  filter_upwards [eventually_ge_atTop K] with n hn b test odd c T small
  exact odd_dimension pos hn odd test.1 c T small

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.fail_mono
#print axioms Green53MedianAffineBlocking.transfer_limit
#print axioms Green53MedianAffineBlocking.five_or_six
#print axioms Green53MedianAffineBlocking.one_or_two
#print axioms Green53MedianAffineBlocking.odd_law
