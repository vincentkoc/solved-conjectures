import ThetaHardyGeometricEnergy

/-! Logarithmically weighted dyadic exceptions imply a prime-normalized counting bound. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyShellTransfer
open ThetaHardyGeometricEnergy ThetaPrimeDensity

def window (P : ℕ → Prop) (A B : ℕ) : Finset ℕ := by
  classical
  exact (Ico A B).filter P

lemma log_bound {a : ℕ} (ha : 0<a) (k : ℕ) {n : ℕ} (hn : n∈Ico (a*4^k) (a*4^(k+1))) :
    0≤log (n:ℝ) ∧ log (n:ℝ)≤(log (a:ℝ)+4)*(1+log ((2^k:ℕ):ℝ)) := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp hn
  have p := (Nat.mul_pos ha (pow_pos (by decide : 0<4) k)).trans_le lo
  have h := log_le_log (Nat.cast_pos.mpr p) (show (n:ℝ)≤((a*4^(k+1):ℕ):ℝ) by exact_mod_cast hi.le)
  have la := log_nonneg (show (1:ℝ)≤a by exact_mod_cast ha)
  have lt := log_nonneg (by norm_num : (1:ℝ)≤2)
  have four : log 4=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
  push_cast at h ⊢
  rw [log_mul (Nat.cast_ne_zero.mpr ha.ne') (by positivity),log_pow,four] at h
  rw [log_pow]
  push_cast at h
  constructor
  · exact log_nonneg (by exact_mod_cast p)
  · have b := log_le_self (by norm_num : (0:ℝ)≤2)
    nlinarith only [h,b,mul_nonneg (mul_nonneg la (Nat.cast_nonneg (α:=ℝ) k)) lt,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) lt]

set_option maxHeartbeats 500000 in
theorem prime_bound (P : ℕ → Prop) {a : ℕ} (ha : 0<a) {B : ℝ} (hB : 0≤B)
    (w : ∀ᶠ k : ℕ in atTop,((window P (a*4^k) (a*4^(k+1))).card:ℝ)*(1+log ((2^k:ℕ):ℝ))^2≤B*(4:ℝ)^k) :
    ∃ C : ℝ,0<C ∧ ∀ X : ℕ,2≤X → ((primeSet P X).card:ℝ)≤C*X/(log X)^2 := by
  classical
  let f (n : ℕ) : ℝ := if P n then (log (n:ℝ))^2 else 0
  let F (n : ℕ) : ℂ := if P n then ((log (n:ℝ)):ℂ) else 0
  have non (n : ℕ) : 0≤f n := by dsimp [f];split_ifs <;> positivity
  have eq (n : ℕ) : ‖F n‖^2=f n := by
    unfold F f;split_ifs
    · rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    · norm_num
  let L := log (a:ℝ)+4
  have zp : 0<L := by dsimp [L];linarith [log_nonneg (show (1:ℝ)≤a by exact_mod_cast ha)]
  have vg : ∀ᶠ k : ℕ in atTop,(∑ n∈Ico (a*4^k) (a*4^(k+1)),f n)≤L^2*B*(4:ℝ)^k := by
    filter_upwards [w] with k hk
    let T := 1+log ((2^k:ℕ):ℝ)
    change (∑ n∈Ico _ _,if P n then (log (n:ℝ))^2 else 0)≤_
    rw [←sum_filter]
    let s := window P (a*4^k) (a*4^(k+1))
    have e : ∀ n∈s,(log (n:ℝ))^2≤(L*T)^2 := by
      intro n hn
      have u := log_bound ha k (mem_filter.mp hn).1
      exact pow_le_pow_left₀ u.1 u.2 2
    apply (sum_le_sum (s:=s) e).trans
    simp only [sum_const,nsmul_eq_mul]
    change (s.card:ℝ)*T^2≤B*(4:ℝ)^k at hk
    linarith only [mul_le_mul_of_nonneg_left hk (sq_nonneg L)]
  obtain ⟨D,d,z⟩ := accumulate non ha (mul_nonneg (sq_nonneg L) hB) vg
  apply count_from_variance P (fun _ => F)
  · refine ⟨2*D,by positivity,?_⟩
    intro N hn
    simp only [eq]
    have q := z (N^64+1) (by omega)
    push_cast at q
    have pos : 1≤(N:ℝ)^64 := one_le_pow₀ (by exact_mod_cast hn)
    nlinarith only [q,mul_le_mul_of_nonneg_left pos d]
  · refine ⟨1,by norm_num,Eventually.of_forall fun N p _ lo _ h => ?_⟩
    rw [one_mul,show F p=((log (p:ℝ)):ℂ) from if_pos h,Complex.norm_real,Real.norm_eq_abs]
    by_cases hN : N=0
    · simp [hN]
    · exact (log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)) (by
        exact_mod_cast (Nat.le_pow (by decide : 0<56)).trans lo)).trans (le_abs_self _)

end Arxiv.«2501.03234».ThetaHardyShellTransfer
#print axioms Arxiv.«2501.03234».ThetaHardyShellTransfer.prime_bound
