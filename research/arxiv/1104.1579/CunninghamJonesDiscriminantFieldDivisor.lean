import CunninghamJonesSquareInSplittingField
import CunninghamJonesQuadraticBankDegree

/-! The discriminant resolvents split in the original joint splitting field.
Independent discriminants force a power of two to divide the original field degree. -/
namespace CunninghamChain.JonesDiscriminantRank
open Polynomial Finset JonesQuadraticShifts
open scoped Classical
noncomputable section

def resolver {K : Type*} [Field K] (d : K) : K[X] := monicQuad ((1-d)/4)

theorem map_resolver {K E : Type*} [Field K] [Field E] (φ : K →+* E) (d : K) :
    (resolver d).map φ=resolver (φ d) := by
  simp [resolver,monicQuad,map_ofNat]

theorem splits_resolver {K : Type*} [Field K] [CharZero K] {d : K} (sq : IsSquare d) :
    (resolver d).Splits := by
  obtain ⟨r,hr⟩ := sq
  apply Splits.of_natDegree_eq_two (x:=(r-1)/2) (degree_quad _)
  simp only [monicQuad,eval_add,eval_pow,eval_X,eval_C,hr]
  ring

theorem monic_discr_map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    {f : R[X]} (mon : f.Monic) (pos : 0<f.natDegree) (φ : R →+* S) :
    (f.map φ).discr=φ f.discr := by
  rw [←signed_eq_discr (mon.map φ) (mon.natDegree_map φ) pos, signed_map, signed_eq_discr mon rfl pos]

theorem resolver_degree {A : Finset ℕ} {d : ℕ → ℚ}
    (ind : ∀ B⊆A,B.Nonempty → ¬IsSquare (∏ k ∈ B,d k)) :
    Module.finrank ℚ (∏ k ∈ A,resolver (d k)).SplittingField=2^A.card := by
  apply independent_quadratic_degree
  intro B sub ne
  have eq (k : ℕ) : quadDisc ((1-d k)/4)=d k := by unfold quadDisc;ring
  simpa only [eq] using ind B sub ne

theorem independent_squares_divide {A : Finset ℕ} {d : ℕ → ℚ}
    (E : Type*) [Field E] [CharZero E] [Algebra ℚ E]
    (ind : ∀ B⊆A,B.Nonempty → ¬IsSquare (∏ k ∈ B,d k))
    (sq : ∀ k∈A, IsSquare (algebraMap ℚ E (d k))) :
    2^A.card ∣ Module.finrank ℚ E := by
  let Q := ∏ k ∈ A,resolver (d k)
  have split : (Q.map (algebraMap ℚ E)).Splits := by
    rw [show Q=∏ k ∈ A,resolver (d k) from rfl,Polynomial.map_prod]
    apply Splits.prod
    intro k hk
    rw [map_resolver]
    exact splits_resolver (sq k hk)
  let j := SplittingField.lift Q split
  let : Algebra Q.SplittingField E := j.toRingHom.toAlgebra
  let : IsScalarTower ℚ Q.SplittingField E := IsScalarTower.of_algebraMap_eq (fun x => (j.commutes x).symm)
  have d := Module.finrank_dvd_finrank_right ℚ Q.SplittingField E
  exact (resolver_degree ind) ▸ d

theorem discriminants_square_in_bank {A : Finset ℕ} {f : ℕ → ℚ[X]}
    (mon : ∀ k ∈ A,(f k).Monic) (pos : ∀ k ∈ A,0<(f k).natDegree) :
    ∀ k ∈ A, IsSquare (algebraMap ℚ (∏ i ∈ A,f i).SplittingField (f k).discr) := by
  let P := ∏ k ∈ A,f k
  let E := P.SplittingField
  let φ := algebraMap ℚ E
  have all : (∏ k ∈ A,(f k).map φ).Splits := by
    change (∏ k ∈ A,(f k).map (algebraMap ℚ P.SplittingField)).Splits
    rw [←Polynomial.map_prod]
    exact SplittingField.splits _
  have each := (splits_prod_iff (fun k hk => ((mon k hk).map φ).ne_zero)).mp all
  intro k hk
  rw [←monic_discr_map (mon k hk) (pos k hk)]
  exact split_discr_square ((mon k hk).map φ) (each k hk)

theorem divisor_of_independent_discriminants {A : Finset ℕ} {f : ℕ → ℚ[X]}
    (mon : ∀ k ∈ A,(f k).Monic) (pos : ∀ k ∈ A,0<(f k).natDegree)
    (ind : ∀ B⊆A,B.Nonempty → ¬IsSquare (∏ k ∈ B,(f k).discr)) :
    2^A.card ∣ Module.finrank ℚ (∏ k ∈ A,f k).SplittingField :=
  independent_squares_divide _ ind (discriminants_square_in_bank mon pos)

#print axioms resolver_degree
#print axioms divisor_of_independent_discriminants
end
end CunninghamChain.JonesDiscriminantRank
