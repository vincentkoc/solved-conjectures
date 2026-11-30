import CunninghamPolylogSieveMass

/-! Rescaling the logarithmic-depth product sieve for a testing band of size
comparable to the number of its forbidden residue classes. -/
namespace Arxiv.«2211.10788».HosoyaDetectorSieve
open Filter Real CunninghamChain.CyclicSieve
open scoped Topology
noncomputable section

def bandParameter (B : ℝ) (X : ℕ) : ℕ := sites B (2*log X)

theorem band_atTop {B : ℝ} (pos : 0<B) : Tendsto (bandParameter B) atTop atTop :=
  (sites_atTop pos).comp ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop
    (by norm_num : (0:ℝ)<2))

/-- The denominator term used at this depth already exceeds the target power of the sample length. -/
theorem detector_parameters {B e : ℝ} (hb : 1<B) (ep : 0<e) (cut : e<(B-1)/(2*B)) :
    ∀ᶠ X : ℕ in atTop, ∃ r : ℕ, 0<r ∧
      let k := bandParameter B X
      let W := (k:ℝ)*log 2/(32*r*log (16*(k:ℝ)^2))
      1≤W ∧ ((4*k)^r)^2 ≤ X ∧ (X:ℝ)^e ≤ W^r := by
  have bp : 0<B := by linarith
  have half : e/2<(B-1)/(4*B) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    have h := (lt_div_iff₀ (by positivity)).mp cut
    linarith only [h]
  have top : Tendsto (fun X : ℕ => 2*log X) atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop (by norm_num)
  filter_upwards [top.eventually (polylog_sieve_parameters hb (by positivity : 0<e/2) half),
    eventually_ge_atTop 1] with X params one
  let t := 2*log X
  let k := bandParameter B X
  let r := depth B t
  let W := (k:ℝ)*log 2/(32*r*log (16*(k:ℝ)^2))
  have radius_eq : radius B t = (4*k)^2 := by dsimp [radius,k,bandParameter,t];ring
  have radius_real : ((radius B t:ℕ):ℝ)=16*(k:ℝ)^2 := by rw [radius_eq];push_cast;ring
  have xp : 0<(X:ℝ) := by exact_mod_cast one
  change 0<r ∧ _ at params
  obtain ⟨rp,wge,level,gain⟩ := params
  refine ⟨r,rp,?_,?_,?_⟩
  · change 1≤W
    change 1 ≤ (k:ℝ)*log 2/(32*r*log (radius B t)) at wge
    rwa [radius_real] at wge
  · have xexp : exp t=(X:ℝ)^2 := by dsimp [t];rw [two_mul,exp_add,exp_log xp,pow_two]
    change ((((radius B t)^r)^2:ℕ):ℝ) ≤ exp t at level
    rw [radius_eq,xexp] at level
    have sq : ((((4*k)^r)^2)^2:ℕ) ≤ X^2 := by
      rw [←pow_mul (4*k) r 2,Nat.mul_comm r 2,pow_mul (4*k) 2 r]
      exact_mod_cast level
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp sq
  · change (X:ℝ)^e ≤ W^r
    have eq : (X:ℝ)^e=exp ((e/2)*t) := by rw [rpow_def_of_pos xp];congr 1;dsimp [t];ring
    rw [eq]
    change exp ((e/2)*t) ≤ ((k:ℝ)*log 2/(32*r*log (radius B t)))^r at gain
    rwa [radius_real] at gain

#print axioms band_atTop
#print axioms detector_parameters
end
end Arxiv.«2211.10788».HosoyaDetectorSieve
