import ThetaHardyChargeMoments
import ThetaHardyMassMesh

/-! An exceptional-set estimate uniform on each bounded mesh of product cutoffs. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyMeshExceptions
open ThetaHardyFullCharge ThetaHardyChargeMesh ThetaOddHyperbolaCount
open ThetaHardyChargeMoments

def exceed (X : ℕ) (f : ℕ → ℝ) (a : ℝ) := (range X).filter fun n => a≤|f n|

theorem moment (X : ℕ) (f : ℕ → ℝ) {a : ℝ} (ha : 0≤a) :
    ((exceed X f a).card:ℝ)*a^2≤∑ n∈range X,(f n)^2 := by
  calc
    _ = ∑ _n∈exceed X f a,a^2 := by simp
    _ ≤ ∑ n∈exceed X f a,(f n)^2 := by
      apply sum_le_sum;intro n hn
      simpa using pow_le_pow_left₀ ha (mem_filter.mp hn).2 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)

def countBad (X M K : ℕ) := (Iic K).biUnion fun j => exceed X (fun n => countCharge n (j*M)) (scale M)

theorem bound (K : ℕ) : ∃ B : ℝ,0≤B ∧ ∀ M X : ℕ,0<M → M^2≤X →
    ((countBad X M K).card:ℝ)*(1+log M)^2≤B*X := by
  obtain ⟨C,hC,v⟩ := counts
  refine ⟨(K+1:ℕ)*(C*(1+(K:ℝ)^2)*K^2),by positivity,?_⟩
  intro M X hm hX
  have realX : (M:ℝ)^2≤X := by exact_mod_cast hX
  have mpos : 0<(M:ℝ) := Nat.cast_pos.mpr hm
  have each (j : ℕ) (hj : j≤K) :
      ((exceed X (fun n => countCharge n (j*M)) (scale M)).card:ℝ)*(1+log M)^2≤
        (C*(1+(K:ℝ)^2)*K^2)*X := by
    have e := (moment X _ (ThetaHyperbolaDilation.scale_pos hm).le).trans (v (j*M) X)
    have jk : (j:ℝ)≤K := by exact_mod_cast hj
    have sq : ((j*M:ℕ):ℝ)^2≤(K:ℝ)^2*M^2 := by push_cast;rw [mul_pow];gcongr
    have upper : ((j*M:ℕ):ℝ)^2≤(K:ℝ)^2*X := sq.trans (by gcongr)
    apply (le_of_mul_le_mul_right · (sq_pos_of_pos mpos) : _)
    calc
      _ = ((exceed X (fun n => countCharge n (j*M)) (scale M)).card:ℝ)*(scale M)^2 := by unfold scale;ring
      _ ≤ _ := e
      _ ≤ C*((X:ℝ)+K^2*X)*((K:ℝ)^2*M^2) := by gcongr
      _ = _ := by ring
  have union := card_biUnion_le (s:=Iic K) (t:=fun j => exceed X (fun n => countCharge n (j*M)) (scale M))
  have c : ((countBad X M K).card:ℝ)≤∑ j∈Iic K,((exceed X (fun n => countCharge n (j*M)) (scale M)).card:ℝ) := by
    exact_mod_cast union
  apply (mul_le_mul_of_nonneg_right c (sq_nonneg _)).trans
  rw [sum_mul]
  apply (sum_le_sum (s:=Iic K) (fun j hj => each j (mem_Iic.mp hj))).trans_eq
  simp [mul_assoc]

end Arxiv.«2501.03234».ThetaHardyMeshExceptions
#print axioms Arxiv.«2501.03234».ThetaHardyMeshExceptions.bound
