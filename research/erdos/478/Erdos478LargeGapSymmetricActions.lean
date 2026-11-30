import Erdos478OddPowerGapActions
import Erdos478BinaryPolynomialWitnesses
import Erdos478RelativeGapIndependence
import Erdos478AlternatingDegreeCriterion

/-! One power of a residue Frobenius moving precisely two roots forces the
full symmetric group in prime degree. The ambient splitting field may be
enlarged arbitrarily in the definition used by the joint prime law. -/
namespace Erdos478.FrobeniusCertificates
open Polynomial NumberField Ideal LocalWitness FrobeniusCounts BinaryGap FirstCollision
  SplittingDensity LowGapAction PoissonGaps Equiv
open scoped Classical
noncomputable section
attribute [local instance] Int.ideal_span_isMaximal_of_prime

theorem gap_fixed_roots (K : Type) [Field K] [Algebra ℚ K] (k : ℕ) (σ : Aut K) :
    fixedGap K k σ=Nat.card {x : Roots ((gapPoly k).map (Int.castRingHom K)) // σ x.val=x.val} := by
  let e : GapRoots K k ≃ Roots ((gapPoly k).map (Int.castRingHom K)) :=
    Equiv.subtypeEquivRight fun x ↦ by simp [GapRoots,rootSet_def,aroots_def,rationalGap,gapPoly]
  apply Nat.card_congr
  apply e.subtypeEquiv
  intro x
  change σ • x=x ↔ σ x.val=x.val
  exact Subtype.ext_iff

theorem certified_swap (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    {k : ℕ} (prime : k.Prime) (sp : ((rationalGap k).map (algebraMap ℚ K)).Splits)
    (cert : certifiedLength k) : ∃ σ : Aut K, fixedGap K k σ+2=k := by
  obtain ⟨p,d,u,v,A,B,C,D,hp,pass⟩ := cert
  let : Fact p.Prime := ⟨hp⟩
  let P : Ideal ℤ := span {(p:ℤ)}
  let : P.IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨J,mx,comp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S:=𝓞 K) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))];exact bot_le)
  let : J.IsMaximal := mx
  let : J.LiesOver P := ⟨comp.symm⟩
  obtain ⟨σ,frob⟩ := residue_lift K p J
  let f := gapPoly k
  have rat : f.map (Int.castRingHom ℚ)=rationalGap k := by simp [f,gapPoly,rationalGap]
  have sep := (GapFamilies.irreducible_gap_rat prime.pos).separable
  change (rationalGap k).Separable at sep
  rw [←rat] at sep sp
  have mapped := sep.map (f:=algebraMap ℚ K)
  rw [map_integer_poly] at mapped sp
  have reg : (f.map (Int.castRingHom (ZMod p))).Separable := by
    simpa [f,gapPoly] using passes_separable (R:=ZMod p) hp.pos pass
  have obs (R : Type) [Field R] [CharP R p] (hs : (f.map (Int.castRingHom R)).Splits) :
      Nat.card {x : Roots (f.map (Int.castRingHom R)) // x.val^(p^d)=x.val}=u.length := by
    have splits : (descPochhammer R k-1).Splits := by simpa [f,gapPoly] using hs
    have count := passes_count hp.pos pass splits
    have eq := pass.2.1
    have hh : Nat.card {x : Roots (descPochhammer R k-1) // x.val^(p^d)=x.val}=u.length := by omega
    have eqf : f.map (Int.castRingHom R)=descPochhammer R k-1 := by simp [f,gapPoly]
    rw [eqf]
    exact hh
  refine ⟨σ^d,?_⟩
  rw [gap_fixed_roots,lifted_power_count K p d u.length J σ frob f (gap_degree prime.pos).monic mapped sp reg obs]
  exact pass.2.1

theorem symmetric_of_certificate {k : ℕ} (prime : k.Prime) (cert : certifiedLength k)
    (K : Type) [Field K] [Algebra ℚ K] [Normal ℚ K]
    [split : Fact (((rationalGap k).map (algebraMap ℚ K)).Splits)] :
    (Gal.galActionHom (rationalGap k) K).range=⊤ := by
  classical
  let F := rationalGap k
  let L := F.SplittingField
  let : NumberField L := ⟨⟩
  let : Normal ℚ L := SplittingField.instNormal F
  let : IsGalois ℚ L := { to_isSeparable := inferInstance,to_normal := SplittingField.instNormal F }
  have sp : (F.map (algebraMap ℚ L)).Splits := SplittingField.splits F
  let e := rootLabels L prime.pos sp
  obtain ⟨σ,hσ⟩ := certified_swap L prime sp cert
  have onto := RelativeGap.full_relative L ∅ prime (by simp) (by simpa [F] using sp) e
    ⟨σ,by simp,hσ⟩
  have onto' : Function.Surjective (numberedAction L e) := by
    intro u
    obtain ⟨g,hg⟩ := onto u
    exact ⟨g.val,hg⟩
  have bound := Nat.card_le_card_of_surjective (numberedAction L e) onto'
  let ek := rootLabels K prime.pos split.out
  have eq := Nat.card_congr ek.permCongr
  apply MonoidHom.range_eq_top.mpr
  apply (Gal.galActionHom_injective F K).bijective_of_nat_card_le _ |>.2
  exact eq.le.trans bound

theorem full_of_certificate {k : ℕ} (prime : k.Prime) (cert : certifiedLength k) : fullGapAction k :=
  fun K _ _ _ _ ↦ Or.inr (symmetric_of_certificate prime cert K)

#print axioms certified_swap
#print axioms symmetric_of_certificate
#print axioms full_of_certificate
end
end Erdos478.FrobeniusCertificates
