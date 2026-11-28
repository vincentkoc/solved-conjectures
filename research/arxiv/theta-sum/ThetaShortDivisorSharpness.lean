import ThetaPrimorialSmallDivisors
import ThetaHorizontalShellDecay
import ThetaPrimeDensity

/-! Half is the infimum possible exponent for the short-divisor estimate over arbitrary integers. -/
namespace Arxiv.«2501.03234».ThetaShortDivisorSharpness
open Finset Filter Real ThetaPrimorialSmallDivisors ThetaShortDivisorEuler ThetaHorizontalShellDecay
noncomputable section

theorem arbitrary_budget {B c : ℝ} (hB : 0<B) (hc : 0≤c) (hc' : c<1/2) (K : ℕ) :
    ∃ k≥K,∃ n : ℕ,0<n ∧ log (n:ℝ)≤B*((k:ℝ)+1)^2 ∧
      ((2:ℝ)^k)^c ≤ ((divisorsTo n (2^k)).card:ℝ) := by
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.mp ThetaPrimeDensity.prime_count_lower
  obtain ⟨a₁,ha₁⟩ := eventually_atTop.mp (absorb (K:=8) (δ:=1-2*c) (by norm_num) (by linarith) 1)
  obtain ⟨J,hJ⟩ := exists_nat_ge (1/B)
  let a := max 1 (max (max K J) (max a₀ a₁))
  have hA : 1≤a := le_max_left ..
  have hKJ : max K J≤a := (le_max_left ..).trans (le_max_right ..)
  have hK : K≤a := (le_max_left ..).trans hKJ
  have hJ' : (1:ℝ)≤(a:ℝ)*B := (div_le_iff₀ hB).mp (hJ.trans (by exact_mod_cast ((le_max_right K J).trans hKJ)))
  have h₀ : a₀≤a := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have h₁ : a₁≤a := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  let t := 2^a
  let y := t^2
  let k := 2*a*t
  let M := y.primeCounting
  have ht : 0<t := Nat.two_pow_pos _
  have ht' : (0:ℝ)<t := by exact_mod_cast ht
  have ht₁ : (1:ℝ)≤t := by exact_mod_cast ht
  have ha' : (0:ℝ)<a := by exact_mod_cast hA
  have hy : a≤y := Nat.lt_two_pow_self.le.trans (Nat.le_self_pow (by decide : 2≠0) t)
  have hk₁ : a≤k := by dsimp [k];nlinarith only [Nat.mul_le_mul_left (2*a) (show 1≤t from ht)]
  have hk₂ : t≤k := by dsimp [k];nlinarith only [Nat.mul_le_mul_right t hA]
  have hR : y^t=2^k := by dsimp [y,t,k];rw [←pow_mul,←pow_mul];ring_nf
  have hy' : (y:ℝ)=(t:ℝ)^2 := by simp [y]
  have ht'₂ : (t:ℝ)=(2:ℝ)^a := by simp [t]
  have hθ := ha₀ y (h₀.trans hy)
  change log 2/2*(y:ℝ)≤(M:ℝ)*log (y:ℝ) at hθ
  rw [hy',log_pow,ht'₂,log_pow] at hθ
  have hpri : (t:ℝ)^2≤4*a*M := by
    have h₂ : 0<log 2 := log_pos (by norm_num)
    apply le_of_mul_le_mul_right (a:=log 2) _ h₂
    rw [ht'₂]
    push_cast at hθ ⊢
    nlinarith only [hθ]
  have hab := ha₁ a h₁
  rw [pow_one,←ht'₂] at hab
  let z := (t:ℝ)^(2*c)
  have hz : 1≤z := one_le_rpow ht₁ (by linarith)
  have he : (t:ℝ)^(1-2*c)*z=t := by
    rw [show z=(t:ℝ)^(2*c) from rfl,←rpow_add ht',show 1-2*c+2*c=1 by ring,rpow_one]
  have hzM : 2*(t:ℝ)*z≤M := by
    have hh := mul_le_mul_of_nonneg_right hab (show 0≤z by linarith)
    rw [he] at hh
    apply le_of_mul_le_mul_right (a:=4*(a:ℝ)) _ (by positivity)
    nlinarith only [hpri,mul_le_mul_of_nonneg_right hh ht'.le,mul_nonneg ht'.le (show 0≤z by linarith)]
  let n := primorial y
  refine ⟨k,hK.trans hk₁,n,primorial_pos _,?_,?_⟩
  · have hn : (n:ℝ)≤(4:ℝ)^y := by exact_mod_cast primorial_le_four_pow y
    have H := log_le_log (by exact_mod_cast primorial_pos y : (0:ℝ)<n) hn
    rw [log_pow,hy'] at H
    have h4 : log 4≤2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;linarith only [log_two_lt_d9]
    have htK : (t:ℝ)≤(k:ℝ)+1 := by
      have hh : (t:ℝ)≤k := by exact_mod_cast hk₂
      linarith
    have hk : (k:ℝ)=2*(a:ℝ)*(t:ℝ) := by simp [k]
    have htb : 2*(t:ℝ)≤B*((k:ℝ)+1) := by
      rw [hk];nlinarith only [hB,mul_le_mul_of_nonneg_right hJ' ht'.le]
    have hpos : 0≤B*((k:ℝ)+1) := by positivity
    nlinarith only [H,mul_le_mul_of_nonneg_left h4 (sq_nonneg (t:ℝ)),mul_le_mul htb htK ht'.le hpos]
  · have hcount : (M.choose t:ℝ)≤((divisorsTo n (2^k)).card:ℝ) := by
      have H := count y t
      rw [hR] at H
      exact_mod_cast H
    refine le_trans ?_ ((choose_lower ht hz hzM).trans hcount)
    apply le_of_eq
    have hR' : (2:ℝ)^k=((t:ℝ)^2)^t := by exact_mod_cast hR.symm
    rw [hR',←rpow_natCast _ t,←rpow_mul (by positivity),←rpow_natCast (t:ℝ) 2,←rpow_mul ht'.le]
    change (t:ℝ)^_=((t:ℝ)^(2*c))^t
    rw [←rpow_natCast,←rpow_mul ht'.le];norm_num;ring_nf

theorem obstruction {c : ℝ} (hc : 0≤c) (hc' : c<1/2) (K : ℕ) :
    ∃ k≥K,∃ n : ℕ,0<n ∧ log (n:ℝ)≤2*((k:ℝ)+1)^2 ∧
      ((2:ℝ)^k)^c ≤ ((divisorsTo n (2^k)).card:ℝ) :=
  arbitrary_budget (by norm_num) hc hc' K

#print axioms arbitrary_budget
#print axioms obstruction
end
end Arxiv.«2501.03234».ThetaShortDivisorSharpness
