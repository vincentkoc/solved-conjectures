import Erdos478GapFrobeniusPeriods
import Erdos478LocalFrobeniusLift
import Erdos478CubicGapTransitivity

/-! A reduction at any auxiliary prime no larger than the gap gives a
fixed-point-free lift. A residue orbit obstruction also excludes order
dividing the gap length. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial NumberField Ideal Function LocalSpacing
noncomputable section

private theorem gap_monic {A : Type*} [CommRing A] [IsDomain A] {k : ℕ} (pos : 0 < k) :
    (descPochhammer A k - 1).Monic := by
  simpa only [translatedGap, Nat.cast_zero, taylor_zero] using (translated_degree A 0 pos).monic

private theorem eval_gap_map {A B : Type*} [CommRing A] [CommRing B] (j : A →+* B) (k : ℕ) (x : A) :
    j ((descPochhammer A k - 1).eval x) = (descPochhammer B k - 1).eval (j x) := by
  rw [← eval_map_apply, Polynomial.map_sub, descPochhammer_map, Polynomial.map_one]

theorem residue_gap_splits {K : Type*} [Field K] [NumberField K] {k : ℕ} (pos : 0 < k)
    (hs : (descPochhammer K k - 1).Splits) (J : Ideal (𝓞 K)) :
    (descPochhammer ((𝓞 K) ⧸ J) k - 1).Splits := by
  let f := descPochhammer ℤ k - 1
  have hK : (f.map (algebraMap ℤ K)).Splits := by simpa [f] using hs
  have integ := FallingGap.splits_over_integers f (gap_monic pos) hK
  have red := integ.map (Ideal.Quotient.mk J)
  simpa [f] using red

theorem rootless_lift {K : Type} [Field K] [NumberField K] {q k : ℕ} [hp : Fact q.Prime]
    (bound : q ≤ k) (J : Ideal (𝓞 K)) [J.IsMaximal] [J.LiesOver (span {(q : ℤ)})]
    (σ : K ≃ₐ[ℚ] K) (lift : ∀ z : 𝓞 K, Ideal.Quotient.mk J (σ • z) = (Ideal.Quotient.mk J z) ^ q)
    (x : (BinaryGap.rationalGap k).rootSet K) : σ (x : K) ≠ x := by
  let pos : 0 < k := hp.out.pos.trans_le bound
  let R := (𝓞 K) ⧸ J
  let : Field R := Ideal.Quotient.field J
  let ι : ZMod q →+* R := LocalWitness.residueEmbedding J
  have root : (descPochhammer K k - 1).eval (x : K) = 0 := by
    have h := (gap_monic (A := ℚ) pos).mem_rootSet.mp x.prop
    simpa only [aeval_def, ← eval_map, Polynomial.map_sub, descPochhammer_map, Polynomial.map_one] using h
  let f := descPochhammer ℤ k - 1
  have int : IsIntegral ℤ (x : K) := ⟨f, gap_monic pos, by
    simpa only [f, aeval_def, ← eval_map, Polynomial.map_sub, descPochhammer_map, Polynomial.map_one] using root⟩
  let z : 𝓞 K := ⟨x, int⟩
  have integral_root : (descPochhammer (𝓞 K) k - 1).eval z = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [eval_gap_map, map_zero]
    exact root
  let y := Ideal.Quotient.mk J z
  have at_y : (descPochhammer R k).eval y = 1 := by
    have red := congrArg (Ideal.Quotient.mk J) integral_root
    rw [eval_gap_map, map_zero, eval_sub, eval_one, sub_eq_zero] at red
    exact red
  intro fixed
  have eq : σ • z = z := Subtype.ext fixed
  have pow_y : y ^ q = y := (lift z).symm.trans (congrArg (Ideal.Quotient.mk J) eq)
  obtain ⟨a, ha⟩ := (LocalWitness.pow_fixed_iff ι y).mp pow_y
  have small : y = (a.val : R) := ha.symm.trans <|
    (congrArg ι (ZMod.natCast_zmod_val a).symm).trans (map_natCast ι a.val)
  rw [small, descPochhammer_eval_coe_nat_of_lt (a.val_lt.trans_le bound)] at at_y
  exact zero_ne_one at_y

theorem lift_power_obstruction {K : Type} [Field K] [NumberField K] {q k : ℕ} [Fact q.Prime]
    (ob : residueObstruction q k) (pos : 0 < k) (hs : (descPochhammer K k - 1).Splits)
    (J : Ideal (𝓞 K)) [J.IsMaximal] [J.LiesOver (span {(q : ℤ)})]
    (σ : K ≃ₐ[ℚ] K) (lift : ∀ z : 𝓞 K, Ideal.Quotient.mk J (σ • z) = (Ideal.Quotient.mk J z) ^ q) :
    σ ^ k ≠ 1 := by
  let R := (𝓞 K) ⧸ J
  let : Field R := Ideal.Quotient.field J
  let ι : ZMod q →+* R := LocalWitness.residueEmbedding J
  let : CharP R q := charP_of_injective_ringHom ι.injective q
  obtain ⟨x, moves⟩ := ob R (residue_gap_splits pos hs J)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  have iter (n : ℕ) : Ideal.Quotient.mk J ((σ ^ n) • z) =
      (fun a : R => a ^ q)^[n] (Ideal.Quotient.mk J z) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, lift, ih, iterate_succ_apply']
  intro short
  apply moves
  change (fun a : R => a ^ q)^[k] (Ideal.Quotient.mk J z) = _
  rw [← iter, short, one_smul]

#print axioms residue_gap_splits
#print axioms rootless_lift
#print axioms lift_power_obstruction
end
end Erdos478.PrimeLengthSieve
