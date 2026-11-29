import ThetaContractedTriangleError
import ThetaTriangleAspectScale

/-! A counterexample needs a negative signed total at exponentially separated numerator and denominator. -/
namespace Arxiv.«2501.03234».ThetaSeparatedTriangleObstruction
open Filter Real ThetaContractedThetaRows ThetaTriangleAspectScale ThetaUpperTriangleMainTerm
noncomputable section

theorem uniform {a ε : ℝ} (ha : 0≤a) (he : 0<ε) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → ∀ Y : ℕ,0<Y → log (Y:ℝ)≤a*root p →
      |(S p:ℝ)-retained p Y-p*log (p:ℝ)/2|≤(128*a^2+ε)*p*log p := by
  have hc := (coefficient a).eventually_lt_const (lt_add_of_pos_right _ he)
  filter_upwards [ThetaContractedTriangleError.original,fit a,hc,root_top.eventually_gt_atTop 0,
    loss_top.eventually_ge_atTop 0] with p H hfit hco hrt hL
  intro hp ho Y hY hlog
  have h := H hp ho Y hY (hfit Y hY hlog)
  have hx : (root p)^2=log (p:ℝ) := sq_sqrt (log_nonneg (by exact_mod_cast hp.one_le))
  have hy : 0≤log (Y:ℝ) := log_nonneg (by exact_mod_cast hY)
  have hm : (2+log (Y:ℝ))*(513*loss p+128*log (Y:ℝ))≤
      (2+a*root p)*(513*loss p+128*a*root p) := by
    apply mul_le_mul (by linarith only [hlog]) (by linarith only [hlog]) (by positivity) (by positivity)
  have hi : (2+a*root p)*(513*loss p+128*a*root p)=
    ((2/root p+a)*(513*(loss p/root p)+128*a))*(root p)^2 := by field_simp
  rw [hi] at hm
  change (2/root p+a)*(513*(loss p/root p)+128*a)<128*a^2+ε at hco
  have hh := hm.trans (mul_le_mul_of_nonneg_right hco.le (sq_nonneg _))
  rw [hx] at hh
  exact h.trans ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg p (α:=ℝ))).trans_eq (by ring))

def width (a : ℝ) (p : ℕ) := ⌊exp (a*root p)⌋₊
def deep (a : ℝ) (p : ℕ) := retained p (width a p)

private theorem width_bounds {a : ℝ} (ha : 0≤a) (p : ℕ) :
    0<width a p ∧ log (width a p:ℝ)≤a*root p := by
  have he := one_le_exp (mul_nonneg ha (sqrt_nonneg (log p)))
  have h₀ : 1≤width a p := (Nat.one_le_floor_iff _).mpr he
  have hw : (width a p:ℝ)≤exp (a*root p) := Nat.floor_le (exp_pos _).le
  exact ⟨h₀,by simpa only [log_exp] using log_le_log (Nat.cast_pos.mpr h₀) hw⟩

theorem original {a b : ℝ} (ha : 0≤a) (hb : b<1/2-128*a^2) (n : ℕ) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → S p≤(n:ℤ)*p →
    deep a p< -b*p*log (p:ℝ) := by
  let ε := (1/2-128*a^2-b)/3
  have hε : 0<ε := by dsimp [ε];linarith only [hb]
  have hl := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [uniform ha hε,hl.eventually_gt_atTop ((n:ℝ)/ε)] with p h hlog
  intro hp ho hS
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hx := h hp ho (width a p) (width_bounds ha p).1 (width_bounds ha p).2
  have hB := (abs_le.mp hx).1
  change (n:ℝ)/ε<log (p:ℝ) at hlog
  have hn := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hlog) hp'
  have hs : (S p:ℝ)≤n*(p:ℝ) := by exact_mod_cast hS
  have hpl := mul_pos hp' (log_pos (by exact_mod_cast hp.one_lt) : 0<log (p:ℝ))
  have hh := mul_pos (sub_pos.mpr hb) hpl
  dsimp [deep,ε] at *
  nlinarith only [hB,hn,hs,hh]

theorem growth {a b : ℝ} (ha : 0≤a) (hb : b<1/2-128*a^2)
    (H : ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → -b*p*log (p:ℝ)≤deep a p)
    (n : ℕ) : type_of% (conjecture_4_4 n) := by
  filter_upwards [original ha hb n,H] with p h hR
  intro hp ho
  by_contra! he
  exact (h hp ho he).not_ge (hR hp ho)


/-- A uniform quantitative version for a small positive logarithmic slope. -/
theorem small {a b c : ℝ} (ha : 0≤a) (hb : b<1/2-128*a^2-c) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → (S p:ℝ)≤c*p*log (p:ℝ) →
    deep a p< -b*p*log (p:ℝ) := by
  let ε := (1/2-128*a^2-c-b)/2
  have hε : 0<ε := by dsimp [ε];linarith only [hb]
  filter_upwards [uniform ha hε] with p h
  intro hp ho hs
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hpl := mul_pos hp' (log_pos (by exact_mod_cast hp.one_lt) : 0<log (p:ℝ))
  have hh := mul_pos (sub_pos.mpr hb) hpl
  have hw := (abs_le.mp (h hp ho (width a p) (width_bounds ha p).1 (width_bounds ha p).2)).1
  dsimp [deep,ε] at *
  nlinarith only [hw,hs,hh]

theorem one_percent :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p → (S p:ℝ)≤1/100*p*log (p:ℝ) →
    deep (1/32) p< -(1/3)*p*log (p:ℝ) :=
  small (by norm_num) (by norm_num)

#print axioms small
#print axioms one_percent


/-- Every sub-square-root logarithmic aspect ratio preserves the half-logarithmic term. -/
theorem subroot (Y : ℕ → ℕ) (hY : ∀ᶠ p in atTop,0<Y p)
    (h : Tendsto (fun p : ℕ => log (Y p:ℝ)/root p) atTop (nhds 0)) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ p : ℕ in atTop,p.Prime → _root_.Odd p →
    |(S p:ℝ)-retained p (Y p)-p*log (p:ℝ)/2|≤ε*p*log p := by
  let a := √ε/16
  have ha : 0<a := div_pos (sqrt_pos.mpr he) (by norm_num)
  have hc : 128*a^2+ε/2=ε := by dsimp [a];nlinarith only [sq_sqrt he.le]
  filter_upwards [uniform ha.le (half_pos he),h.eventually_lt_const ha,hY,
    root_top.eventually_gt_atTop 0] with p hU hw hYp hr
  intro hp ho
  rw [←hc]
  exact hU hp ho (Y p) hYp ((div_lt_iff₀ hr).mp hw).le

#print axioms subroot

#print axioms uniform
#print axioms original
#print axioms growth
end
end Arxiv.«2501.03234».ThetaSeparatedTriangleObstruction
