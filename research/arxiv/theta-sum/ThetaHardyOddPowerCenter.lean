import ThetaHardyCrossoverRows
import ThetaHardyCrossoverPrimitive

/-! Express the alternating sum of moment centers as a single positive sum over odd denominators. -/
noncomputable section
open Filter Topology Finset Real
namespace Arxiv.«2501.03234».ThetaHardyOddPowerCenter
open ThetaHardyCrossoverRows ThetaHardyCrossoverPrimitive ThetaHardyBinomialWeights ThetaHardyPowerReflection

def point (n : ℕ) : ℝ := ↑(2*n+1 : ℕ)
lemma pos (n : ℕ) : 0<point n := by unfold point;positivity
lemma ge_one (n : ℕ) : 1≤point n := by unfold point;exact_mod_cast (by omega : 1≤2*n+1)
lemma next (n : ℕ) : point (n+1)=point n+2 := by unfold point;push_cast;ring
lemma starts : point 0=1 := by norm_num [point]

lemma summable_terms {s : ℝ} (hs : 0<s) : Summable (fun n => (point n)^(-(1+s))) :=
  (Real.summable_nat_rpow.mpr (by linarith : -(1+s)< -1)).comp_injective
    (i:=fun n : ℕ => 2*n+1) (by intro n m h;change 2*n+1=2*m+1 at h;omega)

lemma odd_center {s : ℝ} (hs : 0<s) : center s=∑' n,(point n)^(-(1+s)) := by
  let f (n : ℕ) := if n%2=1 then (1/(n:ℝ))^(1+s) else 0
  have he (n : ℕ) : f (2*n)=0 := by simp [f]
  have ho (n : ℕ) : f (2*n+1)=(point n)^(-(1+s)) := by
    have hm : (2*n+1)%2=1 := by omega
    simp only [f,hm,if_true,one_div]
    change ((point n)⁻¹)^(1+s)=_
    rw [inv_rpow (pos n).le,rpow_neg (pos n).le]
  rw [center_odd hs]
  change (∑' n,f n)=_
  rw [←tsum_even_add_odd (f:=f) (by simpa only [he] using (summable_zero : Summable (fun _ : ℕ => (0:ℝ))))
    (by simpa only [ho] using summable_terms hs)]
  simp only [he,ho,tsum_zero,zero_add]

lemma combine (k : ℕ) (d : ℝ) (n : ℕ) :
    ∑ j∈range k,coefficient k j*(point n)^(-(1+degree d j))=density k d (point n) := by
  have e (j : ℕ) : (point n)^(-(1+degree d j))=((point n)^(-d))^(j+1)/point n := by
    rw [←rpow_mul_natCast (pos n).le]
    rw [show -(1+degree d j)=(-d)*(j+1:ℕ)-1 by unfold degree;ring,rpow_sub_one (pos n).ne']
  simp only [e,←mul_div_assoc,←Finset.sum_div,binomial,density]

theorem series {d : ℝ} (hd : 0<d) (k : ℕ) :
    HasSum (fun n => density k d (point n)) (centerSum k d) := by
  let T j n := coefficient k j*(point n)^(-(1+degree d j))
  have t (j : ℕ) : HasSum (T j) (coefficient k j*center (degree d j)) := by
    rw [odd_center (degree_pos hd j)]
    exact (summable_terms (degree_pos hd j)).hasSum.mul_left _
  have H := hasSum_sum (s:=range k) (fun j _ => t j)
  exact (H.congr_fun (fun n => (combine k d n).symm))

#print axioms odd_center
#print axioms series
end Arxiv.«2501.03234».ThetaHardyOddPowerCenter
