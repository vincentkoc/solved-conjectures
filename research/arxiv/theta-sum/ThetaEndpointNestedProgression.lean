import ThetaEndpointPrimeWindow

/-! A single progression aligns every endpoint packet up to a chosen scale. -/
namespace Arxiv.«2501.03234».ThetaEndpointNestedProgression
open Finset Filter Real ThetaSquarefreeEndpoint ThetaEndpointPrimeWindow ThetaPrimorialPrimeRows
noncomputable section

def lengths (b : ℕ) := ∏ a∈range (b+1),length a
def common (b : ℕ) := padded b*(lengths b)^2

theorem side_pos (a : ℕ) : 0 < side a := by unfold side steps;positivity
theorem side_mono : Monotone side := by
  intro i j h
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 32 (Nat.succ_le_succ h)) (Nat.pow_le_pow_right (by decide) h)

theorem length_pos (a : ℕ) : 0 < length a := by unfold length radius;positivity [side_pos a]
theorem length_mono : Monotone length := by
  intro i j h
  apply Nat.pow_le_pow_left
  apply (Nat.pow_le_pow_left (side_mono h) (steps i)).trans
  exact Nat.pow_le_pow_right (side_pos _) (Nat.pow_le_pow_right (by decide) h)

theorem all_dvd {i b : ℕ} (h : i ≤ b) : modulus (carrier i) (length i) ∣ common b := by
  have hc : carrier i∣carrier b := primorial_dvd_primorial (Nat.pow_le_pow_left (side_mono h) 2)
  have h₁ : 8*carrier i∣padded b := (Nat.mul_dvd_mul_left 8 hc).trans
    ((dvd_mul_right (8*carrier b) ((length b)^2)).trans (dvd_mul_right _ _))
  have h₂ : length i∣lengths b := dvd_prod_of_mem _ (mem_range.mpr (by omega : i < b+1))
  exact Nat.mul_dvd_mul h₁ (pow_dvd_pow_of_dvd h₂ 2)

theorem common_pos (b : ℕ) : 0 < common b := by
  have hh : 0 < lengths b := prod_pos (fun i _ => length_pos i)
  have h := primorial_pos ((side b)^2)
  dsimp only [common,padded,modulus,carrier]
  positivity [length_pos b]

theorem index_le (b : ℕ) : b+1 ≤ common b := by
  have hside : steps b ≤ side b := by
    unfold side
    nlinarith only [Nat.mul_le_mul_right (steps b) (show 1≤32*(b+1) by omega)]
  have hrad : side b ≤ radius b := Nat.le_self_pow (Nat.two_pow_pos b).ne' _
  have hlen : radius b ≤ length b := Nat.le_self_pow (by decide : 2≠0) _
  have h₁ : length b∣modulus (carrier b) (length b) := (dvd_pow_self _ (by decide : 2≠0)).trans (dvd_mul_left ..)
  exact ((Nat.lt_two_pow_self (n:=b)).trans_le (hside.trans (hrad.trans hlen))).trans_le
    (Nat.le_of_dvd (common_pos b) (h₁.trans (all_dvd (le_refl b))))

theorem logs : ∀ᶠ b : ℕ in atTop,1 ≤ log (length b:ℝ) ∧
    32*(log (length b:ℝ))^2 ≤ log (common b:ℝ) ∧
    log (common b:ℝ)≤16384*(log (length b:ℝ))^2 := by
  filter_upwards [sizes,eventually_ge_atTop (2:ℕ)] with b h hb
  let N := length b
  let n := carrier b
  let y := (side b)^2
  let M := lengths b
  let m := common b
  have hN : 0 < N := length_pos b
  have hn : 0 < n := primorial_pos _
  have hM : 0 < M := prod_pos (fun i _ => length_pos i)
  have hm : 0 < m := common_pos b
  have hbR : 2^b ≤ N := by
    have h₁ : steps b ≤ side b := by unfold side;nlinarith only [Nat.mul_le_mul_right (steps b) (show 1≤32*(b+1) by omega)]
    exact (h₁.trans (Nat.le_self_pow (Nat.two_pow_pos b).ne' _)).trans (Nat.le_self_pow (by decide : 2≠0) _)
  have hML : M ≤ N^(b+1) := by
    apply (prod_le_prod' (g:=fun _ => N) (fun i hi => length_mono (show i ≤ b by have := mem_range.mp hi;omega))).trans_eq
    simp
  have hMp : log (M:ℝ)≤((b:ℝ)+1)*log N := by
    have HH := log_le_log (by exact_mod_cast hM : (0:ℝ) < M) (show (M:ℝ)≤(N:ℝ)^(b+1) by exact_mod_cast hML)
    simpa only [log_pow,Nat.cast_add,Nat.cast_one] using HH
  have hb' : (b:ℝ)+1≤3*log N := by
    have hz := log_le_log (by positivity : (0:ℝ)<2^b) (show (2:ℝ)^b ≤ N by exact_mod_cast hbR)
    rw [log_pow] at hz
    have hlow : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
    have hx : 1 ≤ log (N:ℝ) := h.1
    nlinarith only [hx,hz,mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α:=ℝ) b)]
  obtain ⟨hx,hl,hu⟩ := h
  change 1 ≤ log (N:ℝ) at hx
  have hy : (y:ℝ)=(side b:ℝ)^2 := by simp [y]
  have hE : log (m:ℝ)=log 8+log (n:ℝ)+2*log (N:ℝ)+(y:ℝ)*log 2+2*log (M:ℝ) := by
    change log ((8*n*N^2*2^y*M^2:ℕ):ℝ)=_
    push_cast
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_pow,log_pow,log_pow]
    norm_num
  have hc := log_le_log (by exact_mod_cast hn : (0:ℝ) < n) (show (n:ℝ)≤(4:ℝ)^y by exact_mod_cast primorial_le_four_pow y)
  rw [log_pow] at hc
  have htwo : log 2≤1 := by linarith only [log_two_lt_d9]
  have hhalf : (1:ℝ)/2 ≤ log 2 := by linarith only [log_two_gt_d9]
  have h4 : log 4≤2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;linarith
  have h8 : log 8≤3 := by rw [show (8:ℝ)=2^3 by norm_num,log_pow];norm_num;linarith
  have h₈ : 0 ≤ log 8 := log_nonneg (by norm_num)
  have hₙ : 0 ≤ log (n:ℝ) := log_nonneg (by exact_mod_cast hn)
  have hₘ : 0 ≤ log (M:ℝ) := log_nonneg (by exact_mod_cast hM)
  change 8*log (N:ℝ) ≤ side b at hl
  change (side b:ℝ)≤64*log (N:ℝ) at hu
  refine ⟨hx,?_,?_⟩
  · change 32*log (N:ℝ)^2 ≤ log (m:ℝ)
    nlinarith only [hE,h₈,hₙ,hₘ,hx,mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α:=ℝ) y),hy,
      pow_le_pow_left₀ (show 0≤8*log (N:ℝ) by linarith) hl 2]
  · change log (m:ℝ)≤16384*log (N:ℝ)^2
    nlinarith only [hE,h8,h4,hc,hMp,mul_le_mul_of_nonneg_right hb' (show 0 ≤ log (N:ℝ) by linarith),
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) y),mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg (α:=ℝ) y),hy,
      pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (side b)) hu 2,mul_le_mul_of_nonneg_right hx (show 0 ≤ log (N:ℝ) by linarith),hx]

#print axioms all_dvd
#print axioms logs
end
end Arxiv.«2501.03234».ThetaEndpointNestedProgression
