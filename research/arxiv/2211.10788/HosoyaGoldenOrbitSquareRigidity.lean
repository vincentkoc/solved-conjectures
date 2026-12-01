import HosoyaGoldenReflectedPart
import HosoyaRealPolynomialRootLimit
import CunninghamJonesSquareRootAtInfinity

/-! Integer square values on the even golden-unit orbit would force a polynomial square. -/
namespace Arxiv.«2211.10788».HosoyaMixedRank
open HosoyaRadicalClasses Polynomial Filter
open scoped Topology
noncomputable section

def realPoly (p : Golden[X]) : ℝ[X] := p.map realPlace.toRingHom

theorem realPoly_eval (p : Golden[X]) (t : Golden) :
    (realPoly p).eval (realPlace t) = realPlace (p.eval t) :=
  eval_map_apply _ _

theorem realPoly_degree (p : Golden[X]) : (realPoly p).degree=p.degree :=
  degree_map_eq_of_injective realPlace.injective p

theorem realPoly_lead (p : Golden[X]) : (realPoly p).leadingCoeff=realPlace p.leadingCoeff :=
  leadingCoeff_map_of_injective realPlace.injective p

theorem normalized_low {r : ℕ} {q B : Golden[X]} (low : ∀ i, r ≤ i → (q-B).coeff i=0) :
    Tendsto (fun n => normalized r q n-normalized r B n) atTop (𝓝 0) := by
  have gap : (realPoly (q-B)).degree < (X^r : ℝ[X]).degree := by
    rw [realPoly_degree,degree_X_pow]
    exact (degree_lt_iff_coeff_zero _ _).mpr low
  have lim := ((realPoly (q-B)).div_tendsto_atTop_zero_of_degree_lt (X^r) gap).comp orbit_grows
  simpa only [Function.comp_def,realPoly_eval,eval_sub,map_sub,eval_pow,eval_X,sub_div,
    normalized,map_div₀,map_pow] using lim

theorem lattice_rigid {g f : ℕ → ℝ} {c : ℝ} (lat : inLattice f)
    (lim : Tendsto (fun n => g n-f n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, (∃ y : ℕ, g n=(y:ℝ)) → g n=f n+c := by
  obtain ⟨D,dp,hD⟩ := lat
  have dn : (D:ℝ)≠0 := by exact_mod_cast dp.ne'
  filter_upwards [integer_limit_rigid (lim.const_mul (D:ℝ))] with n rigid
  rintro ⟨y,hy⟩
  obtain ⟨z,hz⟩ := hD n
  have close := rigid ⟨(D:ℤ)*(y:ℤ)-z,by push_cast;rw [hy,mul_sub,hz]⟩
  have h : g n-f n=c := mul_left_cancel₀ dn close
  linarith

theorem avoids_orbit_squares {P : Golden[X]} {r : ℕ} (rp : 0<r)
    (deg : P.natDegree=4*r) {a : Golden} (pos : 0<realPlace a) (lead : P.leadingCoeff=a^2)
    (nonsquare : ∀ B : Golden[X], P≠B^2) :
    ∀ᶠ n in atTop, ∀ y : ℕ, P.eval (orbit n)≠(y:Golden)^2*(orbit n)^(2*r) := by
  have an : a≠0 := by intro z;simp [z] at pos
  obtain ⟨q,dq,lq,err⟩ := CunninghamChain.JonesQuadraticShifts.OverField.polynomial_part (m:=2*r)
    (by omega) an (by omega : P.natDegree=2*(2*r)) lead
  obtain ⟨B,f,c,lat,ev,low⟩ := reflect_polynomial q dq.le
  have gp : 0 < (realPoly P).degree := by rw [realPoly_degree,←natDegree_pos_iff_degree_pos,deg];omega
  have gq : 0 < (realPoly q).degree := by rw [realPoly_degree,←natDegree_pos_iff_degree_pos,dq];omega
  have gap : (realPoly P-realPoly q^2).degree < (realPoly q).degree := by
    rw [show realPoly P-realPoly q^2=realPoly (P-q^2) by simp [realPoly],realPoly_degree,realPoly_degree]
    exact degree_lt_degree (dq ▸ err)
  have lp : 0 ≤ (realPoly P).leadingCoeff := by rw [realPoly_lead,lead,map_pow];positivity
  have lqp : 0 ≤ (realPoly q).leadingCoeff := by rw [realPoly_lead,lq];exact pos.le
  have approx := (sqrt_polynomial_error _ _ gp lp gq lqp gap).comp orbit_grows
  let g := fun n => Real.sqrt (realPlace (P.eval (orbit n)))/(realPlace (orbit n))^r
  have grow : Tendsto (fun n => (realPlace (orbit n))^r) atTop atTop :=
    (tendsto_pow_atTop (α:=ℝ) rp.ne').comp orbit_grows
  have dif : Tendsto (fun n => g n-normalized r q n) atTop (𝓝 0) := by
    have h := approx.mul grow.inv_tendsto_atTop
    rw [zero_mul] at h
    apply h.congr (fun n => ?_)
    simp only [Function.comp_apply,Pi.inv_apply,realPoly_eval,g,normalized,div_eq_mul_inv,map_mul,map_inv₀,map_pow]
    ring
  have delta := dif.add (normalized_low low)
  have lim : Tendsto (fun n => g n-f n) atTop (𝓝 c) := by
    have h := delta.add_const c
    simp only [zero_add] at h
    apply h.congr (fun n => ?_)
    simp only [ev]
    ring
  have Bnon : realPoly (P-B^2)≠0 := by
    intro h
    exact nonsquare B (sub_eq_zero.mp ((Polynomial.map_eq_zero_iff realPlace.injective).mp h))
  filter_upwards [lattice_rigid lat lim,
    orbit_grows.eventually ((realPoly (P-B^2)).eventually_atTop_not_isRoot Bnon)] with n rigid no
  intro y eq
  have ot := orbit_pos n
  have x : 0 < (realPlace (orbit n))^r := pow_pos ot _
  have gy : g n=(y:ℝ) := by
    dsimp only [g]
    rw [eq,map_mul,map_pow,map_natCast,map_pow,pow_mul']
    rw [show (y:ℝ)^2*((realPlace (orbit n))^r)^2=((y:ℝ)*(realPlace (orbit n))^r)^2 by ring,
      Real.sqrt_sq (by positivity),mul_div_cancel_right₀ _ x.ne']
  have equal := (rigid ⟨y,gy⟩).trans (ev n).symm
  have value : (y:ℝ)*(realPlace (orbit n))^r=realPlace (B.eval (orbit n)) := by
    rw [gy] at equal
    exact (eq_div_iff x.ne').mp (by simpa [normalized] using equal)
  apply no
  change (realPoly (P-B^2)).eval (realPlace (orbit n))=0
  rw [realPoly_eval,eval_sub,eval_pow,eq,map_sub,map_pow,map_mul,map_pow,map_natCast,map_pow,
    ←value,pow_mul']
  ring

#print axioms avoids_orbit_squares
end
end Arxiv.«2211.10788».HosoyaMixedRank
