import ThetaRectanglePrimeBound
import ThetaIntegerRectangle

/-! An arithmetic approximation to the canonical theta sum in sublinear many cells. -/
namespace Arxiv.«2501.03234».ThetaSublinearRectangle
open Real Filter ThetaRectanglePrimeBound ThetaRectangleScales ThetaArithmeticRectangle
open ThetaIntegerRectangle ThetaDiagonalConstant ThetaDivisibleDiagonal ThetaReciprocalCutoff
open scoped Topology
noncomputable section

abbrev primes := (atTop : Filter ℕ) ⊓ principal {p : ℕ | p.Prime}

def Kernel (e : ℝ) : Prop := ∀ (p : ℕ) [Fact p.Prime] (h k : ZMod p),
  k≠0 → ‖kloosterman h k‖≤2*(p:ℝ)^e

def model (a b : ℝ) (p : ℕ) := log (p:ℝ)/2+diagonalConstant+
  8/π^2*(rational p (cutoff p a) (cutoff p b):ℝ)

theorem convergence {e a b : ℝ} (he : 1/2≤e) (ha : e<a) (hb : 0<b) (hab : a+b<1) (hk : Kernel e) :
    Tendsto (fun p : ℕ => (S p:ℝ)/p-model a b p) primes (𝓝 0) := by
  let s := min (a-e) b/6
  have hs : 0<s := by dsimp [s];positivity
  have hs₁ : e+3*s-a<0 := by dsimp [s];have := min_le_left (a-e) b;linarith
  have hs₂ : 3*s-b<0 := by dsimp [s];have := min_le_right (a-e) b;linarith
  have down {v : ℝ} (hv : v<0) : Tendsto (fun p : ℕ => (p:ℝ)^v) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr hv)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have T := (((down hs₁).const_mul 12).add ((down hs₂).const_mul 16)).add
    ((down (sub_neg.mpr hab)).const_mul 2)
  simp only [mul_zero,add_zero] at T
  have R : Tendsto (fun p : ℕ => residual p (cutoff p a) (cutoff p b)) primes (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    rw [eventually_inf_principal]
    filter_upwards [losses hs,T.eventually_lt_const hε,eventually_ge_atTop (3:ℕ)] with p hL hT hp
    intro h
    have hprime : p.Prime := h
    let : Fact p.Prime := ⟨hprime⟩
    have odd := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
    rw [Real.dist_eq,sub_zero]
    exact (power_bound odd he (by linarith) (by linarith) hb.le (by linarith) hL.1 hL.2 (hk p)).trans_lt hT
  have D := (diagonal_second_order.mono_left (show primes≤atTop from inf_le_left)).sub
    (tendsto_const_nhds (x:=diagonalConstant))
  have T' := R.add D
  simp only [sub_self,add_zero] at T'
  apply T'.congr (fun p => ?_)
  unfold ThetaRectanglePrimeBound.residual model
  ring

/-- The number of rational summands, for any prescribed excess over the kernel exponent. -/
theorem approximation {e : ℝ} (he : 1/2≤e) (he' : e<1) (hk : Kernel e) {ε : ℝ} (hε : 0<ε) :
    ∃ a b : ℝ, e<a ∧ 0<b ∧ a+b<1 ∧
      (∀ p : ℕ,1<p → ((cutoff p a*cutoff p b:ℕ):ℝ)≤(p:ℝ)^(e+ε)) ∧
      Tendsto (fun p : ℕ => (S p:ℝ)/p-model a b p) primes (𝓝 0) := by
  let d := min (1-e) ε/4
  have hd : 0<d := by dsimp [d];positivity
  have h₁ := min_le_left (1-e) ε
  have h₂ := min_le_right (1-e) ε
  have hsum : (e+d)+d<1 := by dsimp [d];linarith
  refine ⟨e+d,d,by linarith,hd,hsum,?_,convergence he (by linarith) hd hsum hk⟩
  intro p hp
  apply (cells hp (by linarith : 0≤e+d) (by linarith) hd.le (by linarith)).trans
  apply rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤p by omega))
  dsimp [d];linarith

theorem original {ε : ℝ} (hε : 0<ε) :
    ∃ a b : ℝ, (3/4:ℝ)<a ∧ 0<b ∧ a+b<1 ∧
      (∀ p : ℕ,1<p → ((cutoff p a*cutoff p b:ℕ):ℝ)≤(p:ℝ)^(3/4+ε)) ∧
      Tendsto (fun p : ℕ => (S p:ℝ)/p-model a b p) primes (𝓝 0) :=
  approximation (by norm_num) (by norm_num) (fun _ _ h k hne => kloosterman_bound h k hne) hε

/-- A common denominator p suffices for all retained cells. -/
def fixedModel (a b : ℝ) (p : ℕ) := log (p:ℝ)/2+diagonalConstant+
  8/π^2*((evaluate p (cutoff p a) (cutoff p b):ℝ)/p)

theorem fixed_convergence {e a b : ℝ} (he : 1/2≤e) (ha : e<a) (hb : 0<b)
    (hab : a+b<1) (hk : Kernel e) :
    Tendsto (fun p : ℕ => (S p:ℝ)/p-fixedModel a b p) primes (𝓝 0) := by
  have H := convergence he ha hb hab hk
  let r := fun p : ℕ => (rational p (cutoff p a) (cutoff p b):ℝ)-
    (fixed p (cutoff p a) (cutoff p b):ℝ)/p
  have hlim := (tendsto_rpow_neg_atTop (show 0<1-(a+b) by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have T : Tendsto r atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlim.eventually_lt_const hε,eventually_gt_atTop (1:ℕ)] with p hz hp
    have hp' : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
    rw [Real.dist_eq,sub_zero]
    apply (rounding (by omega : 0<p) (cutoff p a) (cutoff p b)).trans_lt
    have hC := cells hp (by linarith : 0≤a) (by linarith) hb.le (by linarith)
    rw [Nat.cast_mul] at hC
    apply (div_le_div_of_nonneg_right hC hp'.le).trans_lt
    rw [←rpow_sub_one hp'.ne',show a+b-1= -(1-(a+b)) by ring]
    exact hz
  have L := H.add ((T.mono_left (show primes≤atTop from inf_le_left)).const_mul (8/π^2))
  simp only [mul_zero,add_zero] at L
  apply L.congr (fun p => ?_)
  simp only [model,fixedModel,r,evaluate_eq]
  ring

/-- The signed integer evaluator at the unconditional elementary exponent. -/
theorem original_fixed {ε : ℝ} (hε : 0<ε) :
    ∃ a b : ℝ, (3/4:ℝ)<a ∧ 0<b ∧ a+b<1 ∧
      (∀ p : ℕ,1<p → ((cutoff p a*cutoff p b:ℕ):ℝ)≤(p:ℝ)^(3/4+ε)) ∧
      Tendsto (fun p : ℕ => (S p:ℝ)/p-fixedModel a b p) primes (𝓝 0) := by
  obtain ⟨a,b,ha,hb,hab,hcells,_⟩ := original hε
  exact ⟨a,b,ha,hb,hab,hcells,fixed_convergence (by norm_num) ha hb hab
    (fun _ _ h k hne => kloosterman_bound h k hne)⟩

/-- A pointwise test of the full family of pinned lower-growth assertions. -/
theorem growth_iff {f : ℕ → ℝ} (H : Tendsto (fun p : ℕ => (S p:ℝ)/p-f p) primes (𝓝 0)) :
    (∀ n : ℕ,type_of% (conjecture_4_4 n)) ↔ Tendsto f primes atTop := by
  have hH := Metric.tendsto_nhds.mp H 1 zero_lt_one
  rw [eventually_inf_principal] at hH
  constructor
  · intro hg
    apply tendsto_atTop.mpr
    intro c
    obtain ⟨n,hn⟩ := exists_nat_gt (c+1)
    rw [eventually_inf_principal]
    filter_upwards [hg n,hH,eventually_ge_atTop (3:ℕ)] with p h hE hp
    intro hp'
    have hprime : p.Prime := hp'
    have hh := h hprime (hprime.odd_of_ne_two (by omega))
    have hh' : (n:ℝ)<(S p:ℝ)/p := (lt_div_iff₀ (by exact_mod_cast hprime.pos)).mpr (by exact_mod_cast hh)
    have hE' := hE hp'
    rw [Real.dist_eq,sub_zero,abs_lt] at hE'
    linarith only [hn,hh',hE'.2]
  · intro hg n
    have H' := (tendsto_atTop.mp hg) ((n:ℝ)+1)
    rw [eventually_inf_principal] at H'
    filter_upwards [H',hH] with p h hE
    intro hprime _
    have hh := h hprime
    have hE' := hE hprime
    rw [Real.dist_eq,sub_zero,abs_lt] at hE'
    have hpos : 0<(p:ℝ) := by exact_mod_cast hprime.pos
    have hq : (n:ℝ)<(S p:ℝ)/p := by linarith only [hh,hE'.1]
    exact_mod_cast (lt_div_iff₀ hpos).mp hq

#print axioms original
#print axioms approximation
#print axioms fixed_convergence
#print axioms original_fixed
#print axioms growth_iff
end
end Arxiv.«2501.03234».ThetaSublinearRectangle
