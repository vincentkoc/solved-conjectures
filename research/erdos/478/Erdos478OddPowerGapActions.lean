import Erdos478QuadraticOrbitIsolation
import Erdos478ResidueRootCounts
import Erdos478IntegerGapObservables
import Erdos478OddPrimeFrobeniusObstruction

/-! Higher powers of the lifted residue Frobenius on separable integral roots.
The proof uses the same reduction equivalence as the single-step witness. -/
namespace Erdos478.FrobeniusCertificates
open Polynomial NumberField Ideal LocalWitness FrobeniusCounts BinaryGap
open scoped Classical
noncomputable section
attribute [local instance] Int.ideal_span_isMaximal_of_prime

theorem lifted_power_count (K : Type) [Field K] [NumberField K] (p d n : ℕ) [hp : Fact p.Prime]
    (J : Ideal (𝓞 K)) [J.IsMaximal] [J.LiesOver (span {(p:ℤ)})] (σ : Aut K)
    (frob : ∀ z : 𝓞 K, Ideal.Quotient.mk J (σ • z)=(Ideal.Quotient.mk J z)^p)
    (f : ℤ[X]) (hm : f.Monic) (sep : (f.map (Int.castRingHom K)).Separable)
    (sp : (f.map (Int.castRingHom K)).Splits) (reg : (f.map (Int.castRingHom (ZMod p))).Separable)
    (sample : ∀ (R : Type) [Field R] [CharP R p], (f.map (Int.castRingHom R)).Splits →
      Nat.card {x : Roots (f.map (Int.castRingHom R)) // x.val^(p^d)=x.val}=n) :
    Nat.card {x : Roots (f.map (Int.castRingHom K)) // (σ^d) x.val=x.val}=n := by
  let τ := σ^d
  have iteration (j : ℕ) (z : 𝓞 K) : Ideal.Quotient.mk J ((σ^j) • z)=(Ideal.Quotient.mk J z)^(p^j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ' σ,mul_smul,frob,ih,←pow_mul,pow_succ]
  let O := 𝓞 K
  let R := O ⧸ J
  let _ : Field R := Ideal.Quotient.field J
  let π := Ideal.Quotient.mk J
  let ι := residueEmbedding J (p:=p)
  let fo := f.map (Int.castRingHom O)
  let fp := f.map (Int.castRingHom (ZMod p))
  let fk := f.map (Int.castRingHom K)
  have poly : fo.map π=fp.map ι := (map_integer_poly π f).trans (map_integer_poly ι f).symm
  have sepR : (fo.map π).Separable := poly ▸ reg.map
  let red := reduceRoots π fo (hm.map _) (integral_root_count K f hm sep sp) sepR
  let inc := integralRootEquiv K f hm
  have atRed (z : Roots fo) : (red z).val=π z.val := rfl
  let φ := RingOfIntegers.mapRingHom τ.toRingHom
  have σroot (z : Roots fo) : φ z.val∈fo.roots.toFinset := by
    apply (mem_root_values (hm.map _) _).mpr
    change (f.map (Int.castRingHom O)).eval (φ z.val)=0
    rw [← map_integer_eval,show (f.map (Int.castRingHom O)).eval z.val=0 from (mem_root_values (hm.map _) _).mp z.prop,map_zero]
  have reduceFix (z : Roots fo) : φ z.val=z.val ↔ (red z).val^(p^d)=(red z).val := by
    have comm : π (φ z.val)=(π z.val)^(p^d) := iteration d z.val
    rw [atRed,← comm]
    refine ⟨congrArg π,fun he => ?_⟩
    let w : Roots fo := ⟨φ z.val,σroot z⟩
    exact congrArg Subtype.val (red.injective (show red w=red z from Subtype.ext he))
  have incFix (z : Roots fo) : φ z.val=z.val ↔ τ (inc z).val=(inc z).val :=
    ⟨fun eq => congrArg (fun u : O => (u:K)) eq,fun eq => Subtype.ext eq⟩
  calc
    Nat.card {x : Roots fk // τ x.val=x.val} = Nat.card {z : Roots fo // φ z.val=z.val} :=
      (Nat.card_congr (inc.subtypeEquiv incFix)).symm
    _ = Nat.card {x : Roots (fo.map π) // x.val^(p^d)=x.val} := Nat.card_congr (red.subtypeEquiv reduceFix)
    _ = Nat.card {x : Roots (fp.map ι) // x.val^(p^d)=x.val} := by rw [poly]
    _ = n := by
      let : CharP R p := charP_of_injective_ringHom ι.injective p
      have spO := FallingGap.splits_over_integers f hm sp
      have spR := spO.map π
      change ((f.map (Int.castRingHom O)).map π).Splits at spR
      rw [map_integer_poly] at spR
      change Nat.card {x : Roots ((f.map (Int.castRingHom (ZMod p))).map ι) // _}=n
      rw [map_integer_poly]
      exact sample R spR

#print axioms lifted_power_count
end
end Erdos478.FrobeniusCertificates
