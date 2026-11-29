import ThetaHardyMeshExceptions

/-! At a fixed sample size and mesh, large signed reciprocal masses have a log-squared exceptional bound. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyMassExceptions
open ThetaHardyFullCharge ThetaHardyMeshExceptions ThetaHardyChargeMoments

def massBad (X M K : ℕ) (η : ℝ) := (Iic K).biUnion fun j =>
  exceed X (fun n => massCharge n (j*M)) (η*(1+log M)^2)

lemma harmonic_multiple (M : ℕ) {j K : ℕ} (jk : j≤K) :
    (harmonic (j*M):ℝ)≤(K+1:ℕ)*(1+log M) := by
  have hm := harmonic_le_one_add_log M
  have p : 0≤(harmonic M:ℝ) := by simpa [harmonic] using ThetaReciprocalBlocks.harmonic_mono_real (Nat.zero_le M)
  have v : (harmonic (j*M):ℝ)≤(j:ℝ)*(harmonic M:ℝ) := by exact_mod_cast ThetaReciprocalBlocks.harmonic_product j M
  exact v.trans (mul_le_mul (by exact_mod_cast (show j≤K+1 by omega)) hm p (by positivity))

private lemma real_union {ι : Type*} (s : Finset ι) (f : ι → Finset ℕ) :
    ((s.biUnion f).card:ℝ)≤∑ j∈s,((f j).card:ℝ) := by exact_mod_cast card_biUnion_le (s:=s) (t:=f)

set_option maxHeartbeats 550000 in
theorem bound (K : ℕ) {η : ℝ} (he : 0<η) : ∃ B : ℝ,0≤B ∧ ∀ M X : ℕ,0<M → M^2≤X →
    ((massBad X M K η).card:ℝ)*(1+log M)^2≤B*X := by
  obtain ⟨C,hC,v⟩ := masses
  let A : ℝ := C+(2+4*(K:ℝ)^2)*(K+1:ℕ)^2
  refine ⟨(K+1:ℕ)*(A/η^2),by dsimp [A];positivity,?_⟩
  intro M X hm hx
  have hX : (M:ℝ)^2≤X := by exact_mod_cast hx
  let L := 1+log (M:ℝ)
  have l : 1≤L := by dsimp [L];linarith [log_nonneg (show (1:ℝ)≤M by exact_mod_cast hm)]
  have lpos : 0<L := by linarith
  have each (j : ℕ) (hj : j≤K) :
      ((exceed X (fun n => massCharge n (j*M)) (η*L^2)).card:ℝ)*L^2≤A/η^2*X := by
    have e := (moment X _ (mul_nonneg he.le (sq_nonneg L))).trans (v (j*M) X)
    have hj' : (j:ℝ)≤K := by exact_mod_cast hj
    have sq : ((j*M:ℕ):ℝ)^2≤(K:ℝ)^2*X := by push_cast;rw [mul_pow];gcongr
    have h := harmonic_multiple M hj
    have h0 : 0≤(harmonic (j*M):ℝ) := by simpa [harmonic] using ThetaReciprocalBlocks.harmonic_mono_real (Nat.zero_le (j*M))
    have h' : (harmonic (j*M):ℝ)^2≤((K+1:ℕ)*L)^2 := pow_le_pow_left₀ h0 h 2
    have E : ((exceed X (fun n => massCharge n (j*M)) (η*L^2)).card:ℝ)*(η*L^2)^2≤A*X*L^2 := by
      apply e.trans
      calc
        _ ≤ C*X*L^2+(2*X+4*((K:ℝ)^2*X))*(((K+1:ℕ):ℝ)*L)^2 := by
          apply add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ l))
          exact mul_le_mul (by gcongr) h' (sq_nonneg _) (by positivity)
        _ = _ := by dsimp [A];ring
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos he)]
    apply (le_of_mul_le_mul_right · (sq_pos_of_pos lpos) : _)
    calc
      _ = ((exceed X (fun n => massCharge n (j*M)) (η*L^2)).card:ℝ)*(η*L^2)^2 := by ring
      _ ≤ _ := E
  have c : ((massBad X M K η).card:ℝ)≤∑ j∈Iic K,((exceed X (fun n => massCharge n (j*M)) (η*L^2)).card:ℝ) := by
    exact real_union (Iic K) (fun j => exceed X (fun n => massCharge n (j*M)) (η*L^2))
  apply (mul_le_mul_of_nonneg_right c (sq_nonneg L)).trans
  rw [sum_mul]
  apply (sum_le_sum (s:=Iic K) (fun j hj => each j (mem_Iic.mp hj))).trans_eq
  simp [mul_assoc]

end Arxiv.«2501.03234».ThetaHardyMassExceptions
#print axioms Arxiv.«2501.03234».ThetaHardyMassExceptions.bound
