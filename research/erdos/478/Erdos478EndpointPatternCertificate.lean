import Erdos478AffineEndpointRelations
import Erdos478CoefficientBoxHeight

/-! A single integral form certifies a bounded affine dependence at any
fixed number of endpoints. The ambient variables can outnumber the entries
in a pattern, so several pattern lengths use the same coefficient box. -/
namespace Erdos478.AffineEndpointSets
open Finset Polynomial ProgressionErasures LocalSpacing
noncomputable section

abbrev Entries (s : ℕ) := Fin s × EndpointType

def patternDegree {s : ℕ} (L : List (Entries s)) := wordDegree (fun i => i.2.length) L

def patternForm {s : ℕ} (L : List (Entries s)) (z : EndpointType) : MvPolynomial (Fin s) ℤ :=
  relationValue (fun i => (i.2.poly ℤ).map MvPolynomial.C) (fun i => i.2.length)
    (fun i => MvPolynomial.X i.1) L ((z.poly ℤ).map MvPolynomial.C) z.length
    (∑ i : Fin s,MvPolynomial.X i)

private theorem specialized {s : ℕ} (L : List (Entries s)) (z : EndpointType)
    (K : Type*) [Field K] (a : Fin s → ℤ) :
    ((MvPolynomial.eval a (patternForm L z):ℤ):K)=
      relationValue (fun i => i.2.poly K) (fun i => i.2.length) (fun i => (a i.1:K))
        L (z.poly K) z.length (∑ i : Fin s,(a i:K)) := by
  let ψ := (Int.castRingHom K).comp (MvPolynomial.eval a)
  have poly (e : EndpointType) : ((e.poly ℤ).map MvPolynomial.C).map ψ=e.poly K := by
    rw [Polynomial.map_map,RingHom.ext_int (ψ.comp _) (Int.castRingHom K)]
    exact map_translated _ _ _
  change ψ (patternForm L z)=_
  rw [patternForm,relationValue_map]
  simp only [poly,map_sum,ψ,RingHom.comp_apply,MvPolynomial.eval_X,Int.coe_castRingHom]

theorem pattern_nonzero {s : ℕ} (L : List (Entries s)) (z : EndpointType)
    (gap : patternDegree L<z.length) (a : Fin s → ℤ) (nz : ∑ i,a i≠0) :
    MvPolynomial.eval a (patternForm L z)≠0 := by
  intro zero
  have h := specialized L z ℚ a
  rw [zero,Int.cast_zero] at h
  exact relationValue_nonzero _ _ _ _ (fun i _ => i.2.degree ℚ) _
    (translated_irreducible _ z.positive) (z.degree ℚ).natDegree_eq gap (by exact_mod_cast nz) h.symm

theorem pattern_divides {s p : ℕ} [Fact p.Prime] (L : List (Entries s)) (z : EndpointType)
    (a : Fin s → ℤ) (x : Entries s → ZMod p) (y : ZMod p)
    (roots : ∀ i∈L,(i.2.poly (ZMod p)).IsRoot (x i)) (last : (z.poly (ZMod p)).IsRoot y)
    (linear : (L.map (fun i => (a i.1:ZMod p)*x i)).sum=(∑ i : Fin s,(a i:ZMod p))*y) :
    p∣(MvPolynomial.eval a (patternForm L z)).natAbs := by
  have h := relationValue_zero _ _ _ _ L (fun i _ => i.2.degree (ZMod p))
    (fun i _ => i.2.positive) roots _ (z.degree _).natDegree_eq.le z.positive last linear
  exact Int.ofNat_dvd_left.mp ((CharP.intCast_eq_zero_iff _ p _).mp ((specialized L z (ZMod p) a).trans h))

#print axioms pattern_nonzero
#print axioms pattern_divides
end
end Erdos478.AffineEndpointSets
