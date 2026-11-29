import Green33PronicSquareDistance
import Green33AsymmetricOrderGap
import Green33SquareGap

/-! A pointwise square-deficit lower bound at ordinary full additive
bases whose ambient groups have cyclic quotients of orders three and four. -/
namespace Green33TwelveGap
open Finset Filter Green33ReflectionRigidity Green33CoreSpectrum
open scoped Pointwise Topology
universe u
variable {G:Type u} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- In a reflected set, every missing sum costs four units in the signed
error bound. The other part of that bound is the square deficit. -/
theorem reflected_order (A:Finset G) (c:G) (stable:reflectedPart A c=A)
    (f:G→+ZMod 3) (sur3:Function.Surjective f) (h:G→+ZMod 4) (sur4:Function.Surjective h) :
    (Real.sqrt A.card-Real.sqrt (Real.sqrt A.card)-9)/2≤
      (A.card:ℝ)^2-2*Fintype.card G+4*(univ\(A+A)).card := by
  have cost:=trace_lower A c stable f sur3 h sur4 (error_norm A c stable)
  linarith only [cost]

/-- Uniformly across all finite abelian groups with the two quotients,
every sufficiently large full two-basis has growing square deficit, with
leading coefficient one half at scale √|A|. -/
theorem full_order :
    ∃ L:ℕ,∀ (G:Type u) [AddCommGroup G] [Fintype G] [DecidableEq G] (A:Finset G),
      L≤A.card → A+A=univ → ∀ (f:G→+ZMod 3),Function.Surjective f →
      ∀ (h:G→+ZMod 4),Function.Surjective h →
      (Real.sqrt A.card-Real.sqrt (Real.sqrt A.card)-9)/2≤
        (A.card:ℝ)^2-2*Fintype.card G := by
  have lt:(1:ℝ)/4<Green33AsymmetricGap.threshold := by
    unfold Green33AsymmetricGap.threshold;linarith only [Real.sqrt_nonneg 41]
  obtain ⟨L,cut⟩:=Green33AsymmetricGap.asymmetric_order.{u} lt
  refine ⟨L,fun G _ _ _ A big full f sur3 h sur4=>?_⟩
  by_cases center:∃ c,reflectedPart A c=A
  · obtain ⟨c,eq⟩:=center
    simpa only [full,sdiff_self,bot_eq_empty,card_empty,Nat.cast_zero,mul_zero,add_zero] using
      reflected_order A c eq f sur3 h sur4
  · have asym:∀ c,reflectedPart A c≠A:=not_exists.mp center
    have bound:=cut G A big full asym
    change 1/4*(A.card:ℝ)<(A.card:ℝ)^2-2*Fintype.card G at bound
    have sq:=Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) A.card)
    nlinarith only [sq_nonneg (Real.sqrt A.card-1),sq,bound,Real.sqrt_nonneg (Real.sqrt A.card)]

/-- Every multiple of twelve admits both needed quotients. The existing
finite cyclic square-gap theorem supplies an explicit common cutoff. -/
theorem cyclic_order {q:ℕ+} (div:12∣q.val) (A:Finset (ZMod q)) (full:A+A=univ)
    (large:(10:ℝ)^216≤A.card) :
    (Real.sqrt A.card-Real.sqrt (Real.sqrt A.card)-9)/2≤(A.card:ℝ)^2-2*q.val := by
  let d₃:3∣q.val:=(by decide : 3∣12).trans div
  let d₄:4∣q.val:=(by decide : 4∣12).trans div
  by_cases center:∃ c,reflectedPart A c=A
  · obtain ⟨c,eq⟩:=center
    have bound:=reflected_order A c eq (ZMod.castHom d₃ (ZMod 3)).toAddMonoidHom
      (ZMod.castHom_surjective d₃) (ZMod.castHom d₄ (ZMod 4)).toAddMonoidHom
      (ZMod.castHom_surjective d₄)
    simpa only [full,sdiff_self,bot_eq_empty,card_empty,Nat.cast_zero,mul_zero,add_zero,ZMod.card] using bound
  · have gap:=Green33Coset.square_gap A full large (not_exists.mp center)
    have oneNat:1≤A.card := by
      exact_mod_cast (show (1:ℝ)≤A.card by linarith only [large])
    have lifted:2*(q.val:ℝ)≤((A.card-1:ℕ):ℝ)^2+10 := by exact_mod_cast gap
    rw [Nat.cast_sub oneNat,Nat.cast_one] at lifted
    have ss:=Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) A.card)
    nlinarith only [sq_nonneg (Real.sqrt A.card-1),ss,large,lifted,Real.sqrt_nonneg (Real.sqrt A.card)]

/-- The coefficient one half holds in the usual quantified asymptotic
sense for the square deficit of every full basis on these cyclic orders. -/
theorem cyclic_coefficient {ε:ℝ} (ep:0<ε) :
    ∃ L:ℕ,∀ {q:ℕ+},12∣q.val → ∀ A:Finset (ZMod q),L≤A.card → A+A=univ →
      (1/2-ε)*Real.sqrt A.card≤(A.card:ℝ)^2-2*q.val := by
  have grows:Tendsto (fun k:ℕ=>Real.sqrt (Real.sqrt k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨L,high⟩:=eventually_atTop.mp (grows.eventually_ge_atTop (5/ε))
  refine ⟨max L (10^216),?_⟩
  intro q div A size full
  have huge:(10:ℕ)^216≤A.card:=(le_max_right ..).trans size
  have low:=cyclic_order div A full (by exact_mod_cast huge)
  let r:=Real.sqrt (Real.sqrt A.card)
  have gt:=high A.card ((le_max_left ..).trans size)
  change 5/ε≤r at gt
  have gr:= (div_le_iff₀ ep).mp gt
  have pos:1≤r:=Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by
    exact_mod_cast ((show 1≤(10:ℕ)^216 by decide).trans huge)))
  have sq:r^2=Real.sqrt A.card:=Real.sq_sqrt (Real.sqrt_nonneg _)
  have loss:r+9≤2*ε*Real.sqrt A.card := by
    nlinarith only [mul_le_mul_of_nonneg_right gr (by linarith only [pos] : 0≤r),pos,
      congrArg (fun x:ℝ=>ε*x) sq]
  change (Real.sqrt A.card-r-9)/2≤_ at low
  linarith only [low,loss]

#print axioms reflected_order
#print axioms full_order
#print axioms cyclic_order
#print axioms cyclic_coefficient
end Green33TwelveGap
