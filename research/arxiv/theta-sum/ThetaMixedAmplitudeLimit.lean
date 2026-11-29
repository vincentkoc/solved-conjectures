import ThetaFixedTwistApproximation

/-! After extracting the fixed conductor's character of the moving prime, the remaining complex mixed amplitude has a limit. -/
namespace Arxiv.«2501.03234».ThetaMixedAmplitudeLimit
open Finset Filter Topology Complex DirichletCharacter ThetaPrimitiveMomentLower ThetaConductorPolynomials
open ThetaAmplitudeGaussModel ThetaRamifiedCharacterMean ThetaCoprimeCharacterTensor ThetaPrimeAmplitudeLimit
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ} [NeZero d] (η : DirichletCharacter ℂ d)

def row {p : ℕ} [Fact p.Prime] (P : Poly) :=
  (∑ χ∈good p,(χ⁻¹ (d:ZMod p)*target (tensor η χ))*conj (eval χ P))/(p.totient:ℂ)

def value (P : Poly) (p : ℕ) := if h : p.Prime then
  let _ : Fact p.Prime := ⟨h⟩
  row (p:=p) η P
  else 0

private theorem linear {ι : Type*} (s : Finset ι) (e : ι → ℝ) {r φ : ℝ} (hr : 0 < r)
    (hc : (s.card:ℝ) ≤ φ) (h : ∑ i∈s,e i^2 ≤ r^2*φ) :
    ∑ i∈s,e i ≤ r*φ := by
  have H := sum_le_sum (s:=s) (fun i _ => show (2*r)*e i ≤ r^2+e i^2 by nlinarith only [sq_nonneg (r-e i)])
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at H
  exact le_of_mul_le_mul_left (a:=2*r) (by nlinarith only [H,h,mul_le_mul_of_nonneg_right hc (sq_nonneg r)]) (by positivity)

theorem near (hd : _root_.Odd d) (hη : η.IsPrimitive) (ee : η.Even) (P : Poly) {ε : ℝ} (he : 0 < ε) :
    ∃ z : ℂ,∀ᶠ p : ℕ in primes,‖value η P p-z‖ ≤ ε := by
  let B := size P+1
  have hs : 0 ≤ size P := sum_nonneg fun _ _ => norm_nonneg _
  have hB : 0 < B := by dsimp [B];linarith
  let r := ε/B
  have hr : 0 < r := div_pos he hB
  obtain ⟨Q,hQ⟩ := ThetaFixedTwistApproximation.original hd hη ee (sq_pos_of_pos hr)
  let L := bar d*Q
  let z := ThetaPolynomialCrossMean.diagonal L P/2
  refine ⟨z,?_⟩
  rw [primes,eventually_inf_principal]
  filter_upwards [hQ,ThetaPolynomialCrossMean.stable L P] with p H S
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  have nz := (Nat.totient_pos.mpr hp.pos).ne'
  have dn : (p.totient:ℂ)≠0 := Nat.cast_ne_zero.mpr nz
  have dp : 0 < (p.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  have stab : (∑ χ∈good p,eval χ L*conj (eval χ P))/(p.totient:ℂ)=z := by
    apply (div_eq_iff dn).mpr
    have Y := @S this
    dsimp only [z];linear_combination Y/2
  rw [value,dif_pos hp,←stab, row,←sub_div,←sum_sub_distrib,norm_div,norm_natCast,div_le_iff₀ dp]
  let e := fun χ : DirichletCharacter ℂ p => ‖target (tensor η χ)-eval χ Q‖
  have card : ((good p).card:ℝ) ≤ p.totient := by
    have c := card_le_univ (good p);rw [←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity ℂ p] at c;exact_mod_cast c
  have E := linear (good p) e hr card (@H this)
  apply (norm_sum_le ..).trans
  have m (χ : DirichletCharacter ℂ p) :
      ‖χ⁻¹ (d:ZMod p)*target (tensor η χ)*conj (eval χ P)-eval χ L*conj (eval χ P)‖ ≤ e χ*B := by
    have eq : eval χ L=χ⁻¹ (d:ZMod p)*eval χ Q := by simp only [L,map_mul,bar_eq,←MulChar.star_apply'];rfl
    rw [eq,←sub_mul,←mul_sub,norm_mul,norm_mul,norm_conj]
    apply mul_le_mul _ ((ThetaPolynomialCrossMean.bound χ P).trans (by dsimp [B];linarith)) (norm_nonneg _) (norm_nonneg _)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ((χ⁻¹).norm_le_one (d:ZMod p)) (norm_nonneg _)
  apply (sum_le_sum (fun χ _ => m χ)).trans
  rw [←sum_mul]
  apply (mul_le_mul_of_nonneg_right E hB.le).trans_eq
  dsimp only [r];field_simp

theorem original (hd : _root_.Odd d) (hη : η.IsPrimitive) (ee : η.Even) (P : Poly) :
    ∃ z : ℂ,Tendsto (value η P) primes (𝓝 z) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨z,H⟩ := near η hd hη ee P (show 0 < ε/3 by positivity)
  refine ⟨{x | ‖x-z‖ ≤ ε/3},H,?_⟩
  intro x hx y hy;change ‖x-z‖ ≤ ε/3 at hx;change ‖y-z‖ ≤ ε/3 at hy
  have h := dist_triangle x z y;rw [dist_comm z y] at h
  simp only [dist_eq_norm] at h ⊢
  linarith

#print axioms near
#print axioms original
end
end Arxiv.«2501.03234».ThetaMixedAmplitudeLimit
