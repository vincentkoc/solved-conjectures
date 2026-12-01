import CunninghamJonesFiniteDyadicComposita
import CunninghamJonesDyadicFieldInclusions

/-! Splitting fields and degrees for products of the actual Jones
polynomials, including independently chosen odd parameters. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial IntermediateField Module UniqueFactorizationMonoid
open scoped Function Classical
noncomputable section

theorem splitting_product {ι : Type*} (S : Finset ι) (P : ι → LocalPolynomial)
    (nz : ∀ i∈S, P i≠0) : localSplitting (S.prod P)=S.sup (fun i => localSplitting (P i)) := by
  classical
  rw [Finset.sup_eq_iSup]
  unfold localSplitting
  simp only [rootSet_prod P S (Finset.prod_ne_zero_iff.mpr nz),←Set.iSup_eq_iUnion,
    (@IntermediateField.gc ℚ_[2] _ Dyadic _ _).l_iSup₂]

theorem odd_bank_field {ι : Type*} (S : Finset ι) (t h : ι → ℕ)
    (ot : ∀ i∈S, Odd (t i)) (hp : ∀ i∈S, 0<h i) :
    localSplitting (S.prod (fun i => localJones (t i) (2^(h i))))=indexBank S h := by
  rw [splitting_product]
  · exact Finset.sup_congr rfl (fun i hi => odd_jones_splitting_model (ot i hi) (hp i hi))
  · intro i _
    rw [←(finite_jones_maps _ _).1]
    exact ((finite_monic (by positivity)).map _).ne_zero

theorem odd_bank_canonical_degree {ι : Type*} (S : Finset ι) (t h : ι → ℕ)
    (ot : ∀ i∈S, Odd (t i)) (hp : ∀ i∈S, 0<h i) :
    finrank ℚ_[2] (S.prod (fun i => localJones (t i) (2^(h i)))).SplittingField=
      S.lcm h*S.lcm (fun i => tameConductor (h i)) := by
  rw [canonical_degree,odd_bank_field S t h ot hp,bank_degree S h hp]

theorem odd_bank_galois_order {ι : Type*} (S : Finset ι) (t h : ι → ℕ)
    (ot : ∀ i∈S, Odd (t i)) (hp : ∀ i∈S, 0<h i) :
    let K := (S.prod (fun i => localJones (t i) (2^(h i)))).SplittingField
    Nat.card (K ≃ₐ[ℚ_[2]] K)=S.lcm h*S.lcm (fun i => tameConductor (h i)) := by
  dsimp only
  let P := S.prod (fun i => localJones (t i) (2^(h i)))
  let : IsGalois ℚ_[2] P.SplittingField := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  change Nat.card (P.SplittingField ≃ₐ[ℚ_[2]] P.SplittingField)=_
  rw [IsGalois.card_aut_eq_finrank]
  exact odd_bank_canonical_degree S t h ot hp

theorem odd_bank_full_product_iff {ι : Type*} (S : Finset ι) (t h : ι → ℕ)
    (ot : ∀ i∈S, Odd (t i)) (hp : ∀ i∈S, 0<h i) :
    finrank ℚ_[2] (S.prod (fun i => localJones (t i) (2^(h i)))).SplittingField=
      S.prod (fun i => finrank ℚ_[2] (localJones (t i) (2^(h i))).SplittingField) ↔
    Set.Pairwise ↑S (Nat.Coprime.onFun h) := by
  have degrees : S.prod (fun i => finrank ℚ_[2] (localJones (t i) (2^(h i))).SplittingField)=
      S.prod (fun i => finrank ℚ_[2] (jonesClosure (h i))) :=
    Finset.prod_congr rfl (fun i hi => (canonical_degree _).trans
      (congrArg (fun F : IntermediateField ℚ_[2] Dyadic => finrank ℚ_[2] F)
        (odd_jones_splitting_model (ot i hi) (hp i hi))))
  rw [canonical_degree,odd_bank_field S t h ot hp,degrees]
  exact bank_degree_product_iff S h hp

theorem block_bank_field {ι : Type*} (S : Finset ι) (a h d : ι → ℕ) (Q : ι → LocalPolynomial)
    (hp : ∀ i∈S, 0<h i) (od : ∀ i∈S, Odd (d i))
    (mem : ∀ i∈S, Q i∈normalizedFactors ((finiteModel (4*a i+2) (2^(h i)*d i)).map embedTwo))
    (block : ∀ i∈S, (X-1:Binary)∣blockReduction (Q i)) :
    localSplitting (S.prod Q)=radicalClosure (S.lcm (fun i => tameConductor (h i))) := by
  rw [←(bank_conductor S h hp).1,splitting_product]
  · exact Finset.sup_congr rfl (fun i hi => even_block_splitting (hp i hi) (od i hi) (mem i hi) (block i hi))
  · exact fun i hi => (irreducible_of_normalized_factor _ (mem i hi)).ne_zero

theorem odd_pair_intersection {s t h k : ℕ} (os : Odd s) (ot : Odd t) (hp : 0<h) (kp : 0<k) :
    localSplitting (localJones s (2^h))⊓localSplitting (localJones t (2^k))=
      localSplitting (localJones s (2^(h.gcd k))) := by
  rw [odd_jones_splitting_model os hp,odd_jones_splitting_model ot kp,
    odd_jones_splitting_model os (Nat.gcd_pos_of_pos_left k hp)]
  exact jones_intersection hp kp

theorem odd_pair_disjoint {s t h k : ℕ} (os : Odd s) (ot : Odd t) (hp : 0<h) (kp : 0<k) :
    (localSplitting (localJones s (2^h))).LinearDisjoint (localSplitting (localJones t (2^k))) ↔
      h.Coprime k := by
  rw [odd_jones_splitting_model os hp,odd_jones_splitting_model ot kp]
  exact jones_linear_disjoint hp kp

#print axioms odd_bank_canonical_degree
#print axioms odd_bank_galois_order
#print axioms odd_bank_full_product_iff
#print axioms block_bank_field
#print axioms odd_pair_intersection
#print axioms odd_pair_disjoint
end
end CunninghamChain.JonesFactorCounting.TameFields
