import HosoyaJointPrimeEstimate
import HosoyaJointPrimeScale
import HosoyaJointPrimeLocal

/-! Simultaneous shifted gcd patterns have a finite test for positive density. -/
namespace Arxiv.«2211.10788».JointPrimeGcd
open Finset Filter Real Topology IndexDivisors PrimeGcdAtoms ShiftedGcdLaw ShiftedPrimeTails
open CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

theorem uniform_joint_gap (bv : BombieriVinogradov) {A : ℕ} (ap : 0<A) (ret : A∣Nat.fib A) (E W : ℕ) :
    ∃ η : ℝ, 0<η ∧ ∀ F : Finset Test, good F → (shifts F).card^2=E → weight F=W →
      (∀ q : ℕ,q.Prime → q≤(shifts F).card → q∣A) → (∀ t∈F,t.k^2∣A) →
      (localUnits F A).Nonempty → η ≤ mass F := by
  have loss := (scaled_joint_tail A W E).eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  obtain ⟨K,lower,est,small,big⟩ := (classes_density_lower.and
    ((classes_density_upper bv).and (loss.and (eventually_ge_atTop 2)))).exists
  have kr : 1<(K:ℝ) := by exact_mod_cast (by omega : 1<K)
  have sp : 0<sieveScale K := by
    unfold sieveScale
    have := log_pos (show 1<(K:ℝ)^2 by nlinarith)
    positivity
  let D := (sieveScale K)^E*(A:ℝ)
  have tp : 0<D := by dsimp [D];positivity
  refine ⟨1/(2*D),by positivity,?_⟩
  intro F ok he hw covered pad h
  obtain ⟨a,ha⟩ := h
  obtain ⟨unit,loc⟩ := mem_filter.mp ha
  obtain ⟨lt,au⟩ := mem_filter.mp unit
  have al := mem_range.mp lt
  have ml := (lower F ap al covered).trans (est F ok ap ret al au pad loc)
  rw [he,hw,div_div] at ml
  have tight : (W:ℝ)*rankTail K < 1/(2*D) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    dsimp only [D]
    change (W:ℝ)*rankTail K*A*(sieveScale K)^E < 1/2 at small
    linarith only [small]
  have split : 1/D=2*(1/(2*D)) := by field_simp
  change 1/D ≤ mass F + (W:ℝ)*rankTail K at ml
  linarith only [ml,tight,split]

theorem joint_support_iff (bv : BombieriVinogradov) (F : Finset Test) (ok : good F) {A : ℕ}
    (ap : 0<A) (ret : A∣Nat.fib A) (covered : ∀ q : ℕ,q.Prime → q≤(shifts F).card → q∣A)
    (pad : ∀ t∈F,t.k^2∣A) :
    (0 < mass F ↔ (localUnits F A).Nonempty) ∧ ((witnesses F).Infinite ↔ (localUnits F A).Nonempty) := by
  have kd (t : Test) (ht : t∈F) := (dvd_pow_self t.k (by decide : (2:ℕ)≠0)).trans (pad t ht)
  obtain ⟨η,pos,gap⟩ := uniform_joint_gap bv ap ret ((shifts F).card^2) (weight F)
  have suff (h : (localUnits F A).Nonempty) := pos.trans_le (gap F ok rfl rfl covered pad h)
  exact ⟨⟨fun h => infinite_local ap ret kd (positive_infinite bv ok h),suff⟩,
    ⟨infinite_local ap ret kd,fun h => positive_infinite bv ok (suff h)⟩⟩

theorem factorial_joint_test (bv : BombieriVinogradov) (F : Finset Test) (ok : good F) :
    (0 < mass F ↔ (localUnits F (testModulus F)).Nonempty) ∧
    ((witnesses F).Infinite ↔ (localUnits F (testModulus F)).Nonempty) := by
  obtain ⟨ap,ret,cover,pad⟩ := testModulus_spec F ok
  exact joint_support_iff bv F ok ap ret cover pad

#print axioms uniform_joint_gap
#print axioms joint_support_iff
#print axioms factorial_joint_test
end
end Arxiv.«2211.10788».JointPrimeGcd
