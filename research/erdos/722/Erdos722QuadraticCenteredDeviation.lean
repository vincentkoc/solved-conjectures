import Erdos722CarrierVarianceTail
import Erdos722QuadraticVarianceCalibration
import Erdos722LogarithmicVarianceTilt

/-! The calibrated lower tail pays for permutations even for partial targets. -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

theorem Model.partial_support_le_full {V : Type*} [DecidableEq V] {t k m : ℕ}
    (M : Model V t k m) {T : Finset (Finset V)} (target : uniqueThrough t T) :
    M.supportMean T≤M.fullMean := by
  unfold Model.supportMean Model.fullMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [M.supported_count,←Nat.cast_mul]
  apply Nat.cast_le.mpr
  have cap := sum_le_sum (s:=univ) (fun j (_ : j∈(univ : Finset M.master)) =>
    partial_target_size M.inner (M.candidates_unique target j) (M.candidates_uniform T j) M.order)
  simpa only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,Nat.cast_id] using cap

theorem quadratic_mean_floor {q : ℕ} (hq : 64≤q) (M : Model (Fin (q^2+1)) 3 5 (q+1)) :
    (q:ℝ)^4/64≤M.fullMean := by
  have mean := (local_variance_constants hq M).2.2.2.2.1
  have count : (M.master.card:ℝ)=(q:ℝ)*((q:ℝ)^2+1) := by exact_mod_cast quadratic_master_count (by omega) M
  have b := mul_le_mul_of_nonneg_left mean (Nat.cast_nonneg (α:=ℝ) M.master.card)
  unfold Model.fullMean
  rw [show q+1-3=q-2 by omega]
  change _≤(M.master.card:ℝ)*M.pattern.card/(((q-2).choose 2:ℕ):ℝ)
  rw [mul_div_assoc]
  apply le_trans _ b
  rw [count]
  nlinarith only [sq_nonneg (q:ℝ)]

theorem quadratic_centered_tail {q d a : ℕ} (hq : 64≤q) (hd : 2≤d) (ha : 1≤a)
    (M : Model (Fin (q^2+1)) 3 5 (q+1)) {T : Finset (Finset (Fin (q^2+1)))} (target : uniqueThrough 3 T)
    (W : Finset M.Word) (small : ∀ w∈W,((M.blocks w∩T).card:ℝ)≤M.supportMean T-centeredError q d a*M.fullMean) :
    (W.card:ℝ)≤Fintype.card M.Word*exp (-(24*(a:ℝ)*d*(q:ℝ)^2)) := by
  let s := varianceTilt q d a
  let h : ℝ := varianceRank d a
  have ss : 0≤s := by dsimp only [s,varianceTilt];positivity
  have hu : 0≤h/8 := by dsimp only [h];positivity
  have qpos : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  obtain ⟨_,_,coef,vprice,_,mean⟩ := local_variance_constants hq M
  have bound := mul_le_mul_of_nonneg_left mean ss
  have limit : s*(M.pattern.card/(((q-2).choose 2:ℕ):ℝ))≤h/8 := by
    apply bound.trans_eq
    dsimp only [s,h,varianceTilt];field_simp
  have den : q+1-3=q-2 := by omega
  have fresh : 0<(q+1-5-3).choose (5-3) := Nat.choose_pos (by omega)
  have cut : q+1-5-3=q-7 := by omega
  have raw := M.centered_supported_tail target (by omega) fresh ss hu (by simpa only [den] using limit)
    (by simpa only [den,cut] using coef) (K:=2) (by simpa only [den,cut] using (by linarith only [vprice] :
      1+M.pattern.card*(1/(((q-7).choose 2:ℕ):ℝ)-1/(((q-2).choose 2:ℕ):ℝ))≤2)) W small
  have support := mul_le_mul_of_nonneg_left (M.partial_support_le_full target)
    (show 0≤s^2*exp (h/8)*2 by positivity)
  have tilt := calibrated_centered_tilt ha hd (show 0<q by omega)
  have cost : 0≤1536*(a:ℝ)*d/(q:ℝ)^2 := by positivity
  have floor := quadratic_mean_floor hq M
  have gain := mul_le_mul tilt floor (by positivity : (0:ℝ)≤(q:ℝ)^4/64) (cost.trans tilt)
  have eq : (1536*(a:ℝ)*d/(q:ℝ)^2)*((q:ℝ)^4/64)=24*(a:ℝ)*d*(q:ℝ)^2 := by field_simp;ring
  rw [eq] at gain
  apply raw.trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
  change _≤(s*centeredError q d a-s^2*exp (h/8)*2)*M.fullMean at gain
  linarith only [support,gain]

#print axioms Model.partial_support_le_full
#print axioms quadratic_mean_floor
#print axioms quadratic_centered_tail
end
end Erdos722.BlockRefinements
