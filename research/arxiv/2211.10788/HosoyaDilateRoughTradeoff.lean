import HosoyaDilateBudgetScale
import HosoyaDilateDyadicWindows

/-! The tradeoff between the number of simultaneous dilates and the common roughness cutoff. -/
namespace Arxiv.«2211.10788».RoughMultiples
open Real NeighborRoughGaps

theorem budget_tradeoff :
    ∃ w c : ℝ, 0<w ∧ 0<c ∧ ∀ x : ℝ, scaleCost*(scaleBase:ℝ)^2≤x →
      ∃ h : ℕ, 2≤h ∧ log (gapLength (2*h):ℝ)≤x ∧
        ∀ H : ℕ, 0<H → (H:ℝ)≤w*sqrt x →
          8*H≤radius h ∧ c*x^2*log x/H < (limit h H:ℝ) := by
  let A : ℝ := scaleCost*(scaleBase:ℝ)
  let D := logCost
  let w := 1/(8*A)
  let c := 1/(4*A^2*D)
  have dp : 0<D := log_cost_pos
  have aq : (1:ℝ)≤ scaleBase := by exact_mod_cast scale_base_large.le
  have a1 : 1≤A := (by norm_num [scaleCost] : (1:ℝ)≤ scaleCost).trans
    (by dsimp [A];simpa only [mul_one] using
          mul_le_mul_of_nonneg_left aq (by norm_num [scaleCost] : 0≤ scaleCost))
  have ap : 0<A := zero_lt_one.trans_le a1
  have cp : 0<c := one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos ap)) dp)
  refine ⟨w,c,one_div_pos.mpr (mul_pos (by norm_num) ap),cp,?_⟩
  intro x xl
  obtain ⟨h,hh,gap,upper,hlog⟩ := choose_scale xl
  let T := radius (2*h)
  let B := radius h
  have Ts : T=B^2 := square_radius h
  have Bp : 0<B := by dsimp [B];rw [radius_power];positivity
  have Tp : 0<T := by rw [Ts];positivity
  have xp : 0<x := lt_of_lt_of_le (mul_pos (by norm_num [scaleCost]) (sq_pos_of_pos (zero_lt_one.trans_le aq))) xl
  change x≤A*T at upper
  have norm : x≤(A*(B:ℝ))^2 := by
    rw [mul_pow]
    rw [Ts,Nat.cast_pow] at upper
    exact upper.trans (mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left a1 ap.le] : A≤A^2) (sq_nonneg _))
  have root := sqrt_le_sqrt norm
  rw [sqrt_sq (mul_nonneg ap.le (Nat.cast_nonneg _))] at root
  refine ⟨h,hh,gap,?_⟩
  intro H Hp width
  have Hr : 0<(H:ℝ) := by exact_mod_cast Hp
  have bound : 8*H≤B := by
    have scale : 8*(H:ℝ)≤ sqrt x/A := (mul_le_mul_of_nonneg_left width (by norm_num : (0:ℝ)≤8)).trans_eq
      (by dsimp [w];field_simp)
    have lower : sqrt x/A≤(B:ℝ) := (div_le_iff₀ ap).mpr ((mul_comm A (B:ℝ)) ▸ root)
    exact_mod_cast scale.trans lower
  refine ⟨bound,?_⟩
  have HT : H≤h*T^2 := by
    have hB : H≤B := by omega
    have BT : B≤T := by rw [Ts,pow_two];exact Nat.le_mul_of_pos_left _ Bp
    have Tbig : T≤T^2 := by rw [pow_two];exact Nat.le_mul_of_pos_left _ Tp
    exact hB.trans (BT.trans (Tbig.trans (Nat.le_mul_of_pos_left _ (by omega))))
  let Y := limit h H
  have Yp : 0<Y := Nat.div_pos HT Hp
  have top : h*T^2 < (Y+1)*H := (Nat.div_lt_iff_lt_mul Hp).mp (Nat.lt_succ_self Y)
  have tcap : h*T^2 < 2*Y*H := top.trans_le (Nat.mul_le_mul_right H (by omega))
  have rc : (h:ℝ)*(T:ℝ)^2<2*(Y:ℝ)*H := by exact_mod_cast tcap
  have sq := pow_le_pow_left₀ xp.le upper 2
  change log x≤D*h at hlog
  have prod : x^2*log x ≤ (A*T)^2*(D*h) :=
    (mul_le_mul_of_nonneg_left hlog (sq_nonneg _)).trans (mul_le_mul_of_nonneg_right sq (by positivity))
  have real : c*x^2*log x ≤ (h:ℝ)*(T:ℝ)^2/4 := by
    calc _ = c*(x^2*log x) := by ring
         _ ≤ c*((A*T)^2*(D*h)) := mul_le_mul_of_nonneg_left prod cp.le
         _ = _ := by dsimp [c];field_simp
  apply (div_lt_iff₀ Hr).mpr
  change c*x^2*log x < (Y:ℝ)*H
  nlinarith only [real,rc,mul_nonneg (Nat.cast_nonneg (α:=ℝ) Y) Hr.le]

#print axioms budget_tradeoff
end Arxiv.«2211.10788».RoughMultiples
