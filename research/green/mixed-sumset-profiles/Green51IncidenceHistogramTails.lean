import Green51IncidenceHistogramMeans
import Green51FiniteSliceExchangeTail

/-! # A uniform exponential bound for each empirical representation frequency -/

open scoped Pointwise

open Finset Real Green51UniformSliceConcentration
namespace Green51CrossSumProfiles
open scoped Classical
variable {V W : Type*} [DecidableEq V]

theorem normalized_exchange (E : Finset V) (Y : Finset W) (H : W→Finset V) {c : ℕ}
    (degree : ∀ x∈E,(column Y H x).card≤c) (b j : ℕ) :
    swap_bound E b (fun B => fraction Y H B j) (2*(c:ℝ)/Y.card) := by
  intro B sub sz x hx y hy
  unfold fraction
  rw [←sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ)≤Y.card)]
  exact div_le_div_of_nonneg_right (exchange_bound E Y H degree b j B sub sz x hx y hy) (by positivity)

noncomputable def atom_failures (E : Finset V) (Y : Finset W) (H : W→Finset V) (a b j : ℕ) (ε : ℝ) :=
  deviations E b (fun B => fraction Y H B j) (atom E.card a b j) ε

theorem atom_tail (E : Finset V) (Y : Finset W) (H : W→Finset V) (yp : Y.Nonempty) {a b c j : ℕ}
    (room : b≤E.card) (small : j≤b) (regular : ∀ y∈Y,H y⊆E ∧ (H y).card=a)
    (degree : ∀ x∈E,(column Y H x).card≤c) {K η ε : ℝ}
    (cap : (b:ℝ)*c≤K*Y.card) (kp : 0≤K) (hp : 0≤η) (tilt : 2*η*K≤1) (error : 8*η*K^2≤ε) :
    ((atom_failures E Y H a b j ε).card:ℝ)/(E.card.choose b:ℝ)≤2*exp (-(η*ε/2)*(b:ℝ)) := by
  have yp' : (0:ℝ)<Y.card := by exact_mod_cast yp.card_pos
  let L := 2*(c:ℝ)/Y.card
  let u := η*(b:ℝ)
  have lp : 0≤L := by dsimp [L];positivity
  have up : 0≤u := by dsimp [u];positivity
  have lim : u*L≤2*η*K := by
    dsimp [u,L];rw [←mul_div_assoc,div_le_iff₀ yp']
    nlinarith only [mul_le_mul_of_nonneg_left cap (show 0≤2*η by positivity)]
  have raw := exchange_tail E room (fun B => fraction Y H B j) lp (normalized_exchange E Y H degree b j)
    up (lim.trans tilt) ε
  dsimp only at raw
  rw [histogram_mean E Y H yp regular small,card_powersetCard] at raw
  apply raw.trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  have sq := pow_le_pow_left₀ (mul_nonneg up lp) lim 2
  have e := mul_le_mul_of_nonneg_left error hp
  dsimp [u] at *
  nlinarith only [mul_le_mul_of_nonneg_left sq (show 0≤(b:ℝ) by positivity),
    mul_le_mul_of_nonneg_left e (show 0≤(b:ℝ) by positivity)]

theorem usable_tilt {K ε : ℝ} (kp : 0≤K) (ep : 0<ε) :
    ∃ η : ℝ,0<η ∧ 2*η*K≤1 ∧ 8*η*K^2≤ε := by
  let η := min (1/(2*(K+1))) (ε/(8*(K+1)^2))
  refine ⟨η,lt_min (by positivity) (by positivity),?_,?_⟩
  · have h : η*(2*(K+1))≤1 := (le_div_iff₀ (by positivity)).mp (min_le_left ..)
    nlinarith only [h,show 0≤η from le_min (by positivity) (by positivity)]
  · have h : η*(8*(K+1)^2)≤ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    have p : 0≤η := le_min (by positivity) (by positivity)
    nlinarith only [h,p,mul_nonneg p kp]

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.normalized_exchange
#print axioms Green51CrossSumProfiles.atom_failures
#print axioms Green51CrossSumProfiles.atom_tail
#print axioms Green51CrossSumProfiles.usable_tilt
