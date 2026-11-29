import ThetaTwistedAmplitudePolynomial
import ThetaPolynomialCrossMean

/-! Uniform prime-character approximation with one fixed primitive even twist. -/
namespace Arxiv.«2501.03234».ThetaFixedTwistApproximation
open Finset Filter Complex DirichletCharacter ThetaPrimitiveMomentLower ThetaCoprimeCharacterTensor
open ThetaConductorPolynomials ThetaRamifiedCharacterMean
noncomputable section
variable {d : ℕ} [NeZero d] {η : DirichletCharacter ℂ d}

omit [NeZero d] in
private theorem sign {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p) :
    tensor η χ (-1)=η (-1)*χ (-1) := by
  let u : (ZMod (d*p))ˣ := -1
  change tensor η χ (u:ZMod (d*p))=_
  rw [tensor,MulChar.mul_apply,changeLevel_eq_cast_of_dvd,changeLevel_eq_cast_of_dvd]
  simp [u,ZMod.cast_neg_one]

theorem mem {p : ℕ} [Fact p.Prime] (hc : d.Coprime p) (hη : η.IsPrimitive) (ee : η.Even)
    (χ : DirichletCharacter ℂ p) (hχ : χ∈good p) : tensor η χ∈good (d*p) := by
  obtain ⟨ho,pr⟩ := (mem_good _).mp hχ
  apply (mem_good _).mpr
  refine ⟨?_,primitive hc hη pr⟩
  change tensor η χ (-1)= -1
  rw [sign,show η (-1)=1 from ee,show χ (-1)= -1 from ho,one_mul]

private theorem budget (q : ℕ) [NeZero q] : (good q).card ≤ q.totient := by
  have H := card_le_univ (good q)
  rwa [←Nat.card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at H

theorem original (ho : _root_.Odd d) (hη : η.IsPrimitive) (ee : η.Even) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : Poly,∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
      (∑ χ∈good p,‖target (tensor η χ)-eval χ Q‖^2) ≤ ε*p.totient := by
  classical
  have dpos : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos d))
  obtain ⟨M,T,H⟩ := ThetaCompositeAmplitudePolynomials.original (div_pos he dpos)
  refine ⟨ThetaTwistedAmplitudePolynomial.model η M T,?_⟩
  have top : Tendsto (fun p : ℕ => d*p) atTop atTop := tendsto_atTop_mono (fun p => Nat.le_mul_of_pos_left p (NeZero.pos d)) tendsto_id
  filter_upwards [top.eventually H,eventually_ge_atTop T,eventually_gt_atTop d,eventually_gt_atTop 2] with p h Ht hd h₂
  intro inst
  have hp := Fact.out (p:=p.Prime)
  have hc := (hp.coprime_iff_not_dvd.mpr fun z => hd.not_ge (Nat.le_of_dvd (NeZero.pos d) z)).symm
  have hj := @h (inferInstance : NeZero (d*p)) (ho.mul (hp.odd_of_ne_two h₂.ne'))
  let f (ψ : DirichletCharacter ℂ (d*p)) := ‖target ψ-ThetaCompositeAmplitudePolynomials.truncated M T ψ‖^2
  have sub : (good p).image (tensor η) ⊆ good (d*p) := by
    intro u hu;obtain ⟨χ,hχ,rfl⟩ := mem_image.mp hu;exact mem hc hη ee χ hχ
  have L := sum_le_sum_of_subset_of_nonneg (f:=f) sub (by intros;exact sq_nonneg _)
  rw [sum_image (injective_right η).injOn] at L
  simp_rw [ThetaTwistedAmplitudePolynomial.evaluate η _ Ht]
  apply L.trans (hj.trans ?_)
  have card : ((good (d*p)).card:ℝ) ≤ d.totient*(p.totient:ℝ) := by
    exact_mod_cast (budget (d*p)).trans_eq (Nat.totient_mul hc)
  have R := mul_le_mul_of_nonneg_left card (div_nonneg he.le dpos.le)
  convert R using 1;field_simp

#print axioms mem
#print axioms original
end
end Arxiv.«2501.03234».ThetaFixedTwistApproximation
