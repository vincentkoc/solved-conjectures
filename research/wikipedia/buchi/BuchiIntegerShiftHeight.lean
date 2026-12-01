import BuchiPrimorialShift
import BuchiChebyshevHeight

/-! Superlinear logarithmic height of a nonzero shift for the pinned integer Büchi problem. -/

set_option pp.fullNames true

open Finset Filter Real
namespace Buchi.ConicWindow

theorem scale {M N : ℕ} (large : 2*(10*(N+1))^2 ≤ M) :
    ∃ H Y : ℕ, 4 ≤ H ∧ 2*H ≤ M+1 ∧ 96*Y^2 < H^3 ∧ N ≤ Y ∧
      (M:ℝ)*√(M:ℝ) ≤ 480*Y := by
  let K := (M/2).sqrt
  let Y := K^3/10
  have klo : 10*(N+1) ≤ K := Nat.le_sqrt'.mpr (by omega)
  have k2 : K^2 ≤ M/2 := Nat.sqrt_le' _
  have k3 : K ≤ K^3 := Nat.le_self_pow (by decide) _
  have ky : K^3 < 10*(Y+1) := by dsimp [Y];omega
  have yk : 10*Y ≤ K^3 := by dsimp [Y];omega
  have yn : N ≤ Y := by omega
  have ypos : 0 < Y := by omega
  have width : 96*Y^2 < (K^2)^3 := by
    have sq := Nat.pow_le_pow_left yk 2
    nlinarith only [sq,show 0 < Y^2 by positivity]
  refine ⟨K^2,Y,?_,by omega,width,yn,?_⟩
  · have := Nat.pow_le_pow_left (show 2 ≤ K by omega) 2
    omega
  have top : M/2 < (K+1)^2 := Nat.lt_succ_sqrt' _
  have kk := Nat.pow_le_pow_left (show K+1 ≤ 2*K by omega) 2
  have mr : (M:ℝ) ≤ 8*(K:ℝ)^2 := by
    exact_mod_cast (show M ≤ 8*K^2 by nlinarith [show M ≤ 2*(M/2)+1 by omega])
  have sr : √(M:ℝ) ≤ 3*(K:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [mr,sq_nonneg (K:ℝ)]⟩
  have prod := mul_le_mul mr sr (Real.sqrt_nonneg _) (by positivity)
  have yr : (K:ℝ)^3 ≤ 20*(Y:ℝ) := by exact_mod_cast (show K^3 ≤ 20*Y by omega)
  nlinarith only [prod,yr]

theorem original : ∀ᶠ M : ℕ in atTop, ∀ x a : ℤ,
    (∀ n ∈ range M, IsSquare ((x+(n:ℤ))^2+a)) →
    a = 0 ∨ Real.exp ((M:ℝ)*√(M:ℝ)/3840) ≤ (a.natAbs:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventual_theta
  filter_upwards [eventually_ge_atTop (2*(10*(N+1))^2)] with M hM
  intro x a run
  by_cases zero : a = 0
  · exact Or.inl zero
  right
  obtain ⟨H,Y,hs,hl,hb,hy,hm⟩ := scale hM
  have height := log_height run zero hs hl hb
  have cheb := hN Y hy
  apply (Real.le_log_iff_exp_le (by exact_mod_cast Int.natAbs_pos.mpr zero)).mp
  linarith

theorem original_iff : ∀ᶠ M : ℕ in atTop, IsBuchi M ↔ ∀ x a : ℤ,
    (∀ n ∈ range M, IsSquare ((x+(n:ℤ))^2+a)) →
    Real.exp ((M:ℝ)*√(M:ℝ)/3840) ≤ (a.natAbs:ℝ) → a = 0 := by
  filter_upwards [original] with M hM
  exact ⟨fun h x a run _ => h x a run,fun h x a run =>
    (hM x a run).elim id (h x a run)⟩

theorem counterexample_iff : (¬ (type_of% Buchi.buchi_problem)) ↔
    ∀ᶠ M : ℕ in atTop, ∃ x a : ℤ,
      (∀ n ∈ range M, IsSquare ((x+(n:ℤ))^2+a)) ∧
      Real.exp ((M:ℝ)*√(M:ℝ)/3840) ≤ (a.natAbs:ℝ) := by
  classical
  constructor
  · intro failure
    filter_upwards [original,eventually_ge_atTop 1] with M bound pos
    have bad : ¬ IsBuchi M := fun h => failure ⟨M,pos,h⟩
    unfold IsBuchi at bad
    push Not at bad
    obtain ⟨x,a,run,nz⟩ := bad
    exact ⟨x,a,run,(bound x a run).resolve_left nz⟩
  intro many solved
  obtain ⟨m,_,hm⟩ := solved
  obtain ⟨N,hN⟩ := eventually_atTop.mp many
  obtain ⟨x,a,run,large⟩ := hN (max N m) (le_max_left _ _)
  have z := hm x a (fun n hn => run n (mem_range.mpr ((mem_range.mp hn).trans_le
    (le_max_right _ _))))
  rw [z] at large
  simp only [Int.natAbs_zero,Nat.cast_zero] at large
  exact (not_lt_of_ge large) (Real.exp_pos _)

#print axioms Buchi.ConicWindow.counterexample_iff
#print axioms Buchi.ConicWindow.scale
#print axioms Buchi.ConicWindow.original
#print axioms Buchi.ConicWindow.original_iff

end Buchi.ConicWindow
