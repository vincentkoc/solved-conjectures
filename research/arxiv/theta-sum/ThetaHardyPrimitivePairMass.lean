import ThetaHardyOddPairContent

/-! Exact Euler mass of primitive odd pairs at a positive Mellin excess. -/
noncomputable section
open Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyPrimitivePairMass
open ThetaHardyOddPairContent ThetaHardyPowerReflection ThetaHardyPowerFunction ThetaSignedExtremeSpectrum

def w (d : ℝ) (n : ℕ) := (1/(n:ℝ))^(1+d)
def pair (d : ℝ) (z : ℕ × ℕ) := w d z.1*w d z.2
def mass (d : ℝ) := ∑' z : P,pair d z.val

lemma nn (d : ℝ) (n : ℕ) : 0≤w d n := Real.rpow_nonneg (by positivity) _
lemma mul (d : ℝ) (a b : ℕ) : w d (a*b)=w d a*w d b := by
  unfold w
  rw [Nat.cast_mul,show 1/((a:ℝ)*b)=(1/(a:ℝ))*(1/(b:ℝ)) by simp [one_div,mul_comm]]
  exact Real.mul_rpow (by positivity) (by positivity)

lemma square (d : ℝ) (k : ℕ) : w d k*w d k=w (1+2*d) k := by
  by_cases hk : k=0
  · subst k
    by_cases h : 1+d=0
    · simp [w,h,show 1+(1+2*d)=0 by linarith]
    · simp [w,Real.zero_rpow h,Real.zero_rpow (show 1+(1+2*d)≠0 by intro e;apply h;linarith)]
  unfold w
  rw [← Real.rpow_add (by positivity : 0<1/(k:ℝ))]
  ring_nf

lemma all_summable {d : ℝ} (hd : 0<d) : Summable (w d) := by
  have h := Real.summable_nat_rpow_inv.mpr (show 1<1+d by linarith)
  apply h.congr
  intro n
  simp [w,one_div,Real.inv_rpow (Nat.cast_nonneg n)]

lemma odd_sum {d : ℝ} (hd : 0<d) : (∑' a : O,w d a.val)=center d := by
  rw [center_odd hd]
  refine (tsum_subtype {n : ℕ | n%2=1} (w d)).trans ?_
  apply tsum_congr
  intro n
  by_cases h : n%2=1 <;> simp [Set.indicator,w,h]

lemma pair_summable {d : ℝ} (hd : 0<d) : Summable (pair d) :=
  summable_mul_of_summable_norm (all_summable hd).norm (all_summable hd).norm

lemma weight_eq (d : ℝ) (z : ℕ × ℕ) : weight z^(1+d)=pair d z := by
  change w d (z.1*z.2)=_
  exact mul ..

theorem content_formula {d : ℝ} (hd : 0<d) :
    center d ^ 2 = center (1+2*d)*mass d := by
  have h : 0<1+2*d := by positivity
  have od : Summable (fun a : O => w d a.val) := (all_summable hd).subtype (fun n : ℕ => n%2=1)
  have os : Summable (fun a : O => w (1+2*d) a.val) := (all_summable h).subtype (fun n : ℕ => n%2=1)
  have pp : Summable (fun z : P => pair d z.val) := (pair_summable hd).subtype (fun z : ℕ × ℕ => primitive z)
  rw [sq,← odd_sum hd,← odd_sum h,mass,tsum_mul_tsum_of_summable_norm od.norm od.norm,
    tsum_mul_tsum_of_summable_norm os.norm pp.norm]
  refine (equiv.tsum_eq (fun z : O × O => w d z.1.val * w d z.2.val)).symm.trans ?_
  apply tsum_congr
  rintro ⟨k,z⟩
  change w d (k.val*z.val.1)*w d (k.val*z.val.2)=_
  rw [mul,mul,← square]
  unfold pair
  ring

#print axioms content_formula
end Arxiv.«2501.03234».ThetaHardyPrimitivePairMass
