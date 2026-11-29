import ThetaHardyIdentityTriangles
import ThetaHardyUpperWedgeRows

/-! The descending triangle of signed primitive pairs contributes at most a simple pole. -/
noncomputable section
open Finset Real Filter
namespace Arxiv.«2501.03234».ThetaHardyDescendingTriangle
open ThetaHardyIdentityTriangles ThetaHardyPrimitivePairMass ThetaHardyUpperWedgeRows
open ThetaHardyPowerFunction ThetaHardyPowerReflection ThetaSignedExtremeSpectrum ThetaRowCorrelations

def row (d : ℝ) (b : ℕ) := ∑' u,upper d (u,b)
def oddW (d : ℝ) (n : ℕ) := if n%2=1 then w d n else 0

lemma odd_summable {d : ℝ} (h : 0<d) : Summable (oddW d) := by
  exact ((all_summable h).indicator {n | n%2=1}).congr fun n => by
    by_cases hn : n%2=1 <;> simp [Set.indicator,oddW,hn]

lemma one_row {d : ℝ} (hd : 0<d) : row d 1=center d := by
  rw [row,center_odd hd]
  apply tsum_congr
  intro u
  by_cases hu : u%2=1
  · have hp : primitive (u,1) := by simp [primitive,hu]
    rw [upper,if_pos (by change 1≤u;omega),identity_term hp]
    simp [plus,pair,w,hu]
  · simp [upper,term,primitive,hu]

lemma even_row {b : ℕ} (hb : b%2≠1) (d : ℝ) : row d b=0 := by
  simp [row,upper,term,primitive,hb]

lemma wave_term {b u : ℕ} (hb : 1<b) (hu : b≤u) (d : ℝ) :
    upper d (u,b)=w d b*(w d u*v b u) := by
  rw [upper,if_pos hu]
  by_cases h : primitive (u,b)
  · rw [identity_term h]
    have h' := h
    rcases h' with ⟨ou,ob,hc⟩
    change u%2=1 at ou
    change b%2=1 at ob
    change u.Coprime b at hc
    simp [plus,parity,v,wave,ThetaCotangentTriangle.reciprocalSign,
      ZMod.val_natCast,hb.ne',hc,ou,ob,pair,mul_comm]
  · have nh : ¬(b%2=1 ∧ u%2=1 ∧ u.Coprime b) := by simpa [primitive,and_left_comm,and_assoc] using h
    simp [term,h,v,wave,nh]

lemma later {b : ℕ} (hb : 1<b) {d : ℝ} (hd : 0<d) :
    |row d b|≤4*w d b := by
  have sr := (supper hd).prod_symm.prod_factor b
  have h := sr.sum_add_tsum_nat_add b
  change (∑ i ∈ range b,upper d (i,b))+(∑' i,upper d (i+b,b))=row d b at h
  rw [sum_eq_zero (fun i hi => by simp [upper,not_le.mpr (mem_range.mp hi)]),zero_add] at h
  rw [← h]
  simp_rw [wave_term hb (Nat.le_add_left b _) d, Nat.add_comm _ b]
  rw [tsum_mul_left,abs_mul,abs_of_nonneg (nn d b)]
  apply (mul_le_mul_of_nonneg_left (tail hb hd) (nn d b)).trans
  calc
    w d b*(w d b*(4*b)) = 4*w d b*(w d b*b) := by ring
    _ ≤ 4*w d b*1 := mul_le_mul_of_nonneg_left (budget hd (by omega)) (mul_nonneg (by norm_num) (nn d b))
    _ = _ := mul_one _

theorem total {d : ℝ} (hd : 0<d) : |∑' z,upper d z|≤5*center d := by
  have sr : Summable (row d) := (supper hd).prod_symm.prod
  have e : (∑' z,upper d z)=∑' b,row d b :=
    ((Equiv.prodComm ℕ ℕ).tsum_eq (upper d)).symm.trans (supper hd).prod_symm.tsum_prod
  let atom (b : ℕ) := if b=1 then center d else 0
  have sa : Summable atom := summable_of_ne_finset_zero (s:={1}) (by intro x hx;simp_all [atom])
  have sc : 0≤center d := ((by positivity : 0≤1/(2*d))).trans (ThetaHardyPowerCenter.bounds hd).1
  have bound (b : ℕ) : ‖row d b‖≤4*oddW d b+atom b := by
    rw [Real.norm_eq_abs]
    by_cases h : b=1
    · subst b;rw [one_row hd,abs_of_nonneg sc];simp [oddW,atom,w]
    by_cases ob : b%2=1
    · simpa [oddW,atom,h,ob] using later (by omega : 1<b) hd
    · simp [even_row ob,oddW,atom,h,ob]
  rw [e,← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm sr.norm).trans
  apply (sr.norm.tsum_le_tsum bound (((odd_summable hd).mul_left 4).add sa)).trans_eq
  rw [((odd_summable hd).mul_left 4).tsum_add sa,tsum_mul_left]
  have ho : (∑' b,oddW d b)=center d := (center_odd hd).symm
  simp [ho,atom]
  ring

#print axioms later
#print axioms total
end Arxiv.«2501.03234».ThetaHardyDescendingTriangle
