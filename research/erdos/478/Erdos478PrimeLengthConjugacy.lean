import Erdos478OddPrimeFrobeniusObstruction
import Erdos478PrimeDerangements

/-! A local residue obstruction at any auxiliary prime at most the prime
gap length forces double transitivity in the rational root action. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial Ideal NumberField Function BinaryGap
noncomputable section
attribute [local instance] Int.ideal_span_isMaximal_of_prime

theorem gap_pair_conjugacy_of_obstruction {l q : ℕ} (hl : l.Prime) [Fact q.Prime]
    (bound : q ≤ l) (ob : residueObstruction q l)
    {a b c d : (rationalGap l).rootSet (rationalGap l).SplittingField}
    (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : (rationalGap l).SplittingField ≃ₐ[ℚ] (rationalGap l).SplittingField,
      σ (a : _) = (c : _) ∧ σ (b : _) = (d : _) := by
  classical
  let : Fact l.Prime := ⟨hl⟩
  let F := rationalGap l
  let K := F.SplittingField
  let : NumberField K := ⟨⟩
  let : Normal ℚ K := SplittingField.instNormal F
  let : Fact ((F.map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits F⟩
  let : IsGalois ℚ K := { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal F }
  let P : Ideal ℤ := span {(q : ℤ)}
  let : P.IsMaximal := Int.ideal_span_isMaximal_of_prime q
  obtain ⟨J, hJ, hcomp⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K) P
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]; exact bot_le)
  let : J.IsMaximal := hJ
  let : J.LiesOver P := ⟨hcomp.symm⟩
  obtain ⟨σ, lift⟩ := LocalWitness.residue_lift K q J
  have hs : (descPochhammer K l - 1).Splits := by
    have split : ((descPochhammer ℚ l - 1).map (algebraMap ℚ K)).Splits := SplittingField.splits F
    simpa using split
  have hfix (x : F.rootSet K) : σ (x : K) ≠ x := rootless_lift bound J σ lift x
  have hp : σ ^ l ≠ 1 := lift_power_obstruction ob hl.pos hs J σ lift
  have irr : Irreducible F := GapFamilies.irreducible_gap_rat hl.pos
  have hd : F.natDegree = l := by
    change (descPochhammer ℚ l - 1).natDegree = l
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa [descPochhammer_natDegree] using hl.pos),
      descPochhammer_natDegree]
  let ρ := (Gal.galActionHom F K).comp (Gal.restrict F K)
  have ri : Injective (Gal.restrict F K) := (Finite.injective_iff_surjective).mpr (Gal.restrict_surjective F K)
  have hf (x : F.rootSet K) : ρ σ x ≠ x := fun he =>
    hfix x ((Gal.galActionHom_restrict F K σ x).symm.trans (congrArg Subtype.val he))
  obtain ⟨τ, ha, hb⟩ := PrimeDifferences.two_transitive_of_derangement ρ
    ((Gal.galActionHom_injective F K).comp ri)
    ((card_rootSet_eq_natDegree irr.separable (SplittingField.splits F)).trans hd)
    (hd ▸ Gal.prime_degree_dvd_card irr (hd ▸ hl)) hf hp hab hcd
  exact ⟨τ, (Gal.galActionHom_restrict F K τ a).symm.trans (congrArg Subtype.val ha),
    (Gal.galActionHom_restrict F K τ b).symm.trans (congrArg Subtype.val hb)⟩

theorem ternary_gap_pair_conjugacy {l : ℕ} (hl : l.Prime) (chosen : ternaryClass l)
    {a b c d : (rationalGap l).rootSet (rationalGap l).SplittingField}
    (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : (rationalGap l).SplittingField ≃ₐ[ℚ] (rationalGap l).SplittingField,
      σ (a : _) = (c : _) ∧ σ (b : _) = (d : _) :=
  gap_pair_conjugacy_of_obstruction hl (by unfold ternaryClass at chosen; omega : 3 ≤ l)
    (ternary_residue_obstruction chosen) hab hcd

#print axioms gap_pair_conjugacy_of_obstruction
#print axioms ternary_gap_pair_conjugacy
end
end Erdos478.PrimeLengthSieve
