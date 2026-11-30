import AliquotNearEdgeRows
import LemoinePrimeSupplyEstimate

/-! A dyadic lower count for odd rows with near-maximal possible preimages. -/
namespace UntouchableNumber.InverseEdge

open Finset Filter Real
open Lemoine.RepresentationCounts

noncomputable def cutoff (N : ℕ) : ℕ := ⌈32*log (2*(N:ℝ))⌉₊

theorem dyadic_edge_count : ∀ᶠ N : ℕ in atTop,
    (N:ℝ) ≤ 16*((edgeRows N (cutoff N)).card:ℝ)*log (2*(N:ℝ)) := by
  have top : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).mpr tendsto_natCast_atTop_atTop
  have sub := Real.isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/128)
  filter_upwards [dyadic_prime_supply,eventually_ge_atTop (64:ℕ),top.eventually sub] with N supply big small
  let P := dyadicPrimes N
  let H := cutoff N
  let R := (edgeRows N H).card
  let L := log (2*(N:ℝ))
  have posN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have natN : (64:ℝ) ≤ N := by exact_mod_cast big
  have posL : 0 < L := Real.log_pos (by linarith)
  have subL : L ≤ (1/128:ℝ)*(2*N) := by
    change ‖L‖ ≤ (1/128)*‖2*(N:ℝ)‖ at small
    simpa only [Real.norm_eq_abs,abs_of_pos posL,abs_of_pos (by linarith : 0<2*(N:ℝ))] using small
  have ceilL : 32*L ≤ (H:ℝ) := Nat.le_ceil _
  have inside : ∀ p ∈ P, N < p ∧ p ≤ 2*N ∧ p.Prime := by
    intro p hp
    obtain ⟨interval,prime⟩ := mem_filter.mp hp
    exact ⟨(mem_Ioc.mp interval).1,(mem_Ioc.mp interval).2,prime⟩
  obtain ⟨b,count,gaps⟩ := row_supply (H:=H) P big inside
  change P.card ≤ R+b+1 at count
  have k : (P.card:ℝ) ≤ R+b+1 := by exact_mod_cast count
  have g : (b:ℝ)*H ≤ N := by exact_mod_cast gaps
  have long : (b:ℝ)*(32*L) ≤ N :=
    (mul_le_mul_of_nonneg_left ceilL (Nat.cast_nonneg b)).trans g
  have sk := mul_le_mul_of_nonneg_right k posL.le
  change (N:ℝ) ≤ 8*(P.card:ℝ)*L at supply
  change (N:ℝ) ≤ 16*(R:ℝ)*L
  nlinarith only [subL,supply,long,sk]

theorem original_dyadic_rows : ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ,
    (N:ℝ) ≤ 16*(S.card:ℝ)*log (2*(N:ℝ)) ∧
    ∀ m ∈ S, Odd m ∧ 2*N < m ∧ m ≤ 4*N+1 ∧ ¬ m.IsUntouchable ∧
      ∃ z : ℕ, IsGreatest {n : ℕ | (∑ d ∈ n.properDivisors, d)=m} z ∧
        4*z ≤ (m-1)^2 ∧ ((m-1:ℕ):ℝ)^2 ≤ 4*z+(32*log (2*(N:ℝ))+1)^2 := by
  filter_upwards [dyadic_edge_count,eventually_ge_atTop (1:ℕ)] with N count pos
  refine ⟨edgeRows N (cutoff N),count,?_⟩
  intro m hm
  classical
  obtain ⟨interval,odd,z,great,lo,hi⟩ := mem_filter.mp hm
  obtain ⟨l,r⟩ := mem_Ioc.mp interval
  refine ⟨odd,l,r,(original_preimage m).2 ⟨z,great.1⟩,z,great,lo,?_⟩
  have npos : (1:ℝ) ≤ N := by exact_mod_cast pos
  have lpos : 0 ≤ log (2*(N:ℝ)) := log_nonneg (by linarith)
  have ceilU : (cutoff N:ℝ) < 32*log (2*(N:ℝ))+1 := Nat.ceil_lt_add_one (by positivity)
  have q := (pow_le_pow_left₀ (Nat.cast_nonneg (cutoff N)) ceilU.le 2)
  have hr : ((m-1:ℕ):ℝ)^2 ≤ 4*z+((cutoff N:ℕ):ℝ)^2 := by exact_mod_cast hi
  linarith

theorem original_type : (type_of% @UntouchableNumber.unique_odd_untouchable_conjecture) ↔
    (∀ {m : ℕ}, Odd m → (m.IsUntouchable ↔ m=5)) := Iff.rfl

#print axioms UntouchableNumber.InverseEdge.dyadic_edge_count
#print axioms UntouchableNumber.InverseEdge.original_dyadic_rows
#print axioms UntouchableNumber.InverseEdge.original_type

end UntouchableNumber.InverseEdge
