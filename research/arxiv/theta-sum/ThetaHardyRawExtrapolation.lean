import ThetaHardyRawBinomial
import ThetaHardyDegreeSpacing
import ThetaHardyBinomialBlocks

/-! A deterministic moving-cutoff estimate, acting on every profile whose raw cutoffs have a power error. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyRawExtrapolation
open ThetaHardyProductIncrements ThetaHardyBinomialSamples ThetaHardyBinomialWeights ThetaHardyBinomialBlocks
open ThetaHardyEndpointWeights ThetaHardyRawBinomial ThetaProfiniteUnits ThetaHardyDegreeSpacing

def segment (k : ℕ) (d : ℝ) (a z : ℕ) (x : G) (y : ℝ) :=
  ∑ i∈Ico a z,step k d i*(raw i x-y)

lemma by_parts {k : ℕ} (hk : 0<k) (d : ℝ) (x : G) (y : ℝ) {N : ℕ} (hn : 1≤N) :
    finite k d N x-y=weight k d N*(raw N x-y)+segment k d 1 N x y := by
  induction N,hn using Nat.le_induction with
  | base =>
    have empty : ThetaHardyEndpointTriangles.triangle 1=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hu,hb,h⟩ := ThetaHardyEndpointTriangles.mem.mp hz
      have G : 1*2≤z.1*z.2 := Nat.mul_le_mul hu hb
      omega
    simp [finite,raw,segment,empty,weight,loss,multiplier,zero_pow hk.ne']
  | succ n hn ih =>
    have e := ThetaHardyRawBinomial.next k n d x
    have add : segment k d 1 (n+1) x y=segment k d 1 n x y+step k d n*(raw n x-y) := sum_Ico_succ_top hn _
    rw [add,step]
    linarith only [e,ih]

lemma block {k a z : ℕ} {d B : ℝ} (hd : 0<d) (ha : 0<a) (hz : a≤z) {x : G} {y : ℝ}
    (H : ∀ i∈Ico a z,|raw i x-y|≤B) : |segment k d a z x y|≤(weight k d a-weight k d z)*B := by
  unfold segment
  apply (abs_sum_le_sum_abs ..).trans
  rw [←telescopes k d hz,sum_mul]
  apply sum_le_sum
  intro i hi
  have nn := step_nonneg hd.le (ha.trans_le (mem_Ico.mp hi).1) k
  rw [abs_mul,abs_of_nonneg nn]
  exact mul_le_mul_of_nonneg_left (H i hi) nn

theorem estimate {b A : ℝ} (hb : 0<b) (hA : 0≤A) {x : G} {y : ℝ}
    (H : ∀ i : ℕ,0< i → |raw i x-y|≤A*(i:ℝ)^(-b))
    {k M : ℕ} (hk : 0<k) (hm : 0<M) {d : ℝ} (hd : 0<d) :
    |model k d x-y|≤A*((loss d M)^k+(M:ℝ)^(-b)) := by
  have past {i : ℕ} (hi : 0< i) : |raw i x-y|≤A := (H i hi).trans (mul_le_of_le_one_right hA
    (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hi) (neg_nonpos.mpr hb.le)))
  have late {i : ℕ} (hi : M≤ i) : |raw i x-y|≤A*(M:ℝ)^(-b) := (H i (hm.trans_le hi)).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hm) (by exact_mod_cast hi)
      (neg_nonpos.mpr hb.le)) hA)
  apply le_of_tendsto (((ThetaHardyRawBinomial.limit k hd x).sub_const y).abs)
  filter_upwards [eventually_ge_atTop M] with N hn
  have lo := block (k:=k) hd (by decide : 0<1) hm (fun i hi => past (mem_Ico.mp hi).1)
  have hi := block (k:=k) hd hm hn (fun i h => late (mem_Ico.mp h).1)
  have top := mul_le_mul_of_nonneg_left (late hn) (bounded hd.le (hm.trans_le hn) k).1
  have join : segment k d 1 N x y=segment k d 1 M x y+segment k d M N x y := (sum_Ico_consecutive _ hm hn).symm
  rw [by_parts hk d x y (hm.trans_le hn),join]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (bounded hd.le (hm.trans_le hn) k).1]
  have w : weight k d 1-weight k d M=(loss d M)^k := by
    simp [weight,loss,multiplier,zero_pow hk.ne']
  rw [w] at lo
  have z := mul_le_mul_of_nonneg_right (bounded hd.le hm k).2
    (mul_nonneg hA (rpow_nonneg (Nat.cast_nonneg M) (-b)))
  linarith only [top,lo,hi,abs_add_le (segment k d 1 M x y) (segment k d M N x y),z]

#print axioms by_parts
#print axioms estimate
end Arxiv.«2501.03234».ThetaHardyRawExtrapolation
