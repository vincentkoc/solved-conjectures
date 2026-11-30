import ThetaHardyOrbitDisplacement

/-! Second differences of the signed Hardy power mark in two disjoint prime coordinates. -/
noncomputable section
open Real
namespace Arxiv.«2501.03234».ThetaHardyMixedPrimeDifferences
open ThetaHardyFlipTerms ThetaHardyPowerFunction ThetaHardyPowerReflection ThetaHardyPowerTail
open ThetaHardyTranslatedRows ThetaHardyFlipSeparation ThetaProfiniteUnits
open ThetaSignedExtremeSpectrum ThetaHardyPowerPeriods ThetaHardyOrbitDisplacement

lemma fixed_term {p : ℕ} (hp : p.Prime) (v : (ZMod p)ˣ) {z : ℕ×ℕ} (hb : ¬p∣z.2)
    (d : ℝ) (x : G) : term d z (shift hp v*x)=term d z x := by
  let : NeZero z.2 := ⟨fun h => hb (h ▸ dvd_zero p)⟩
  simp only [term,fixed_row hp hb]

theorem mixed {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (distinct : p≠q)
    (v : (ZMod p)ˣ) (w : (ZMod q)ˣ) {d : ℝ} (hd : 0<d) (x : G) :
    |(mark d (shift hp v*(shift hq w*x))-mark d (shift hq w*x))-
      (mark d (shift hp v*x)-mark d x)|≤2*budget d*scale p d*scale q d := by
  let a := shift hp v
  let b := shift hq w
  let D := fun z => (term d z (a*(b*x))-term d z (b*x))-(term d z (a*x)-term d z x)
  have hdif : Summable D := ((summable_term hd _).sub (summable_term hd _)).sub
    ((summable_term hd _).sub (summable_term hd _))
  let f := (stretch p) ∘ (stretch q)
  have inj : Function.Injective f := (inject hp).comp (inject hq)
  have restrict : ∑' z,D z=∑' z,D (f z) := by
    symm
    apply inj.tsum_eq
    rintro ⟨u,c⟩ h
    by_cases cp : p∣c
    · by_cases cq : q∣c
      · have pair := ((Nat.coprime_primes hp hq).mpr distinct).mul_dvd_of_dvd_of_dvd cp cq
        obtain ⟨k,hk⟩ := pair
        exact ⟨(u,k),Prod.ext rfl (by change p*(q*k)=c;rw [hk];ring)⟩
      · exfalso
        apply h
        dsimp only [D]
        rw [mul_left_comm a b x,fixed_term hq w cq,fixed_term hq w cq]
        ring
    · exfalso
      apply h
      dsimp only [D]
      rw [fixed_term hp v cp,fixed_term hp v cp]
      ring
  have cap (z : ℕ×ℕ) : ‖D (f z)‖≤(4*scale p d*scale q d)*weight z^(1+d) := by
    apply (norm_sub_le ..).trans
    apply (add_le_add (norm_sub_le ..) (norm_sub_le ..)).trans
    apply (add_le_add (add_le_add (majorant ..) (majorant ..)) (add_le_add (majorant ..) (majorant ..))).trans
    dsimp only [f,Function.comp_apply]
    rw [factor,factor]
    ring_nf
    rfl
  have rhs := (summable_weights hd).mul_left (4*scale p d*scale q d)
  have H := (norm_tsum_le_tsum_norm (hdif.comp_injective inj).norm).trans
    ((hdif.comp_injective inj).norm.tsum_le_tsum cap rhs)
  rw [Real.norm_eq_abs,tsum_mul_left] at H
  simp only [Function.comp_apply] at H
  change |(mark d (a*(b*x))-mark d (b*x))-(mark d (a*x)-mark d x)|≤_
  unfold mark
  rw [← (summable_term hd _).tsum_sub (summable_term hd _),
    ← (summable_term hd _).tsum_sub (summable_term hd _),
    ← (Summable.sub (summable_term hd _) (summable_term hd _)).tsum_sub
      (Summable.sub (summable_term hd _) (summable_term hd _))]
  change |∑' z,D z|≤_
  rw [restrict]
  apply H.trans
  unfold budget
  have := mul_pos (scale_pos hp d) (scale_pos hq d)
  linarith only [this]

#print axioms mixed
end Arxiv.«2501.03234».ThetaHardyMixedPrimeDifferences
