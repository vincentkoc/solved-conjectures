import Erdos722SteinerExactPlaneSpectrum

/-! # The leading constant in the share of attainable index-four intersections -/
namespace Erdos722.PlaneSpectrum
open Filter Topology FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def shareFunction (t : ℝ) := 6*(5+15*t-30*t^2+12*t^3)/((4-t^2)*(4-2*t^2))

private theorem scaled_share {n A R : ℕ} (hn : 2≤n)
    (total : 6*A=(4*n^2-1)*(4*n^2-2)) (hit : 2*R+30*n=5*n^3+15*n^2+12) :
    (2*n:ℝ)*((R:ℝ)/A)=shareFunction (1/(n:ℝ)) := by
  have two : 2≤4*n^2 := by nlinarith
  have one : 1≤4*n^2 := by omega
  have r : 2*(R:ℝ)+30*n=5*(n:ℝ)^3+15*(n:ℝ)^2+12 := by exact_mod_cast hit
  have a : 6*(A:ℝ)=(4*(n:ℝ)^2-1)*(4*(n:ℝ)^2-2) := by
    have h := congrArg (fun k : ℕ => (k:ℝ)) total
    simpa only [Nat.cast_mul,Nat.cast_sub one,Nat.cast_sub two,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using h
  have hp : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have e₁ : (4:ℝ)*(n:ℝ)^2-1≠0 := by nlinarith [show (2:ℝ)≤n by exact_mod_cast hn]
  have e₂ : (4:ℝ)*(n:ℝ)^2-2≠0 := by nlinarith [show (2:ℝ)≤n by exact_mod_cast hn]
  have RR : (R:ℝ)=(5*(n:ℝ)^3+15*(n:ℝ)^2+12-30*n)/2 := by linarith
  have AA : (A:ℝ)=(4*(n:ℝ)^2-1)*(4*(n:ℝ)^2-2)/6 := by linarith
  rw [RR,AA,shareFunction]
  field_simp
  ring

theorem attainable_share_constant (a : ∀ d : ℕ,AllFillings (d+3))
    (maximal : ∀ d,Nat.card (automorphisms (design (d+3) (by omega) (a d)))=4^(d+3+1)) :
    Tendsto (fun d => (2:ℝ)^(d+3+1)*((reached (by omega) (a d)).card/(planeSet (by omega) (a d)).card : ℝ))
      atTop (𝓝 (15/8)) := by
  let t (d : ℕ) := 1/(2:ℝ)^(d+3)
  have zero : Tendsto t atTop (𝓝 0) :=
    (show Tendsto (fun d : ℕ => (1:ℝ)/2^d) atTop (𝓝 0) from tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))).comp (tendsto_add_atTop_nat 3)
  have cont : ContinuousAt shareFunction 0 := by unfold shareFunction;fun_prop (disch := norm_num)
  have limit := cont.tendsto.comp zero
  have val : shareFunction 0=15/8 := by norm_num [shareFunction]
  rw [val] at limit
  apply limit.congr
  intro d
  obtain ⟨_,total,hit⟩ := maximal_exact_spectrum (by omega) (a d) (maximal d)
  have n2 : 2≤2^(d+3) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1≤d+3)
  have eq := scaled_share n2 total hit
  simpa only [Function.comp_apply,t,Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ) (d+3),mul_comm (2:ℝ)] using eq.symm

#print axioms attainable_share_constant
end
end Erdos722.PlaneSpectrum