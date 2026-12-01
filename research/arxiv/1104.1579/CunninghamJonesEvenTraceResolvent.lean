import CunninghamJonesEvenTraceDescent
import CunninghamJonesEvenTraceSymmetry

/-! A polynomial in the coefficients records the vanishing of a partial sum of root values. -/
namespace CunninghamChain.JonesEvenTrace
open Finset Polynomial
open scoped Classical
noncomputable section
variable {I R T : Type*} [CommRing R] [CommRing T]

def atValue (A : ℤ[X]) (x : R) : R := A.eval₂ (Int.castRingHom R) x

theorem map_atValue (φ : R →+* T) (A : ℤ[X]) (x : R) :
    φ (atValue A x)=atValue A (φ x) := by
  rw [atValue,Polynomial.hom_eval₂,atValue]
  congr 1
  exact Subsingleton.elim _ _

def entry (A : ℤ[X]) (i : I) : MvPolynomial I ℤ := atValue A (MvPolynomial.X i)

theorem rename_entry (A : ℤ[X]) (π : Equiv.Perm I) (i : I) :
    MvPolynomial.rename π (entry A i) = entry A (π i) := by
  change (MvPolynomial.rename π).toRingHom (atValue A (MvPolynomial.X i))=_
  rw [map_atValue]
  simp [entry]

theorem value_entry (A : ℤ[X]) (a : I → R) (i : I) :
    coordinates a (entry A i)=atValue A (a i) := by
  simp [entry,map_atValue,coordinates,MvPolynomial.eval₂Hom_X']

def subsetSum (A : ℤ[X]) (s : Finset I) : MvPolynomial I ℤ :=
  ∑ i ∈ s, entry A i

variable [Fintype I]

def subsetProduct (A : ℤ[X]) (s : Finset I) : MvPolynomial I ℤ :=
  ∏ t ∈ univ.powersetCard s.card, subsetSum A t

theorem product_symmetric (A : ℤ[X]) (s : Finset I) : (subsetProduct A s).IsSymmetric := by
  classical
  intro τ
  simp only [subsetProduct,map_prod]
  apply Finset.prod_bij (fun t _ => t.map τ.toEmbedding)
  · intro t ht
    simpa only [mem_powersetCard,subset_univ,true_and,card_map] using ht
  · intro t _ u _ h
    exact Finset.map_injective _ h
  · intro t ht
    refine ⟨t.map τ.symm.toEmbedding,?_,?_⟩
    · simpa only [mem_powersetCard,subset_univ,true_and,card_map] using ht
    · ext i
      simp
  · intro t _
    simp [subsetSum,rename_entry]

def obstruction (A : ℤ[X]) (s : Finset I) (f : R[X]) : R :=
  descend (subsetProduct A s) (product_symmetric A s) f

theorem obstruction_map (A : ℤ[X]) (s : Finset I) (f : R[X]) (φ : R →+* T) :
    φ (obstruction A s f)=obstruction A s (f.map φ) :=
  descend_map _ _ _ _

theorem obstruction_roots (A : ℤ[X]) (s : Finset I) (a : I → R) :
    obstruction A s (rootPolynomial a)=∏ t ∈ univ.powersetCard s.card, ∑ i ∈ t, atValue A (a i) := by
  classical
  rw [obstruction,descend_roots]
  simp [subsetProduct,subsetSum,value_entry]

def totalForm (A : ℤ[X]) : MvPolynomial I ℤ := ∑ i, entry A i

theorem total_symmetric (A : ℤ[X]) : (totalForm (I:=I) A).IsSymmetric := by
  intro π
  simp only [totalForm,map_sum,rename_entry]
  exact Equiv.sum_comp π (entry A)

def totalValue (A : ℤ[X]) (f : R[X]) : R :=
  descend (totalForm (I:=I) A) (total_symmetric A) f

theorem total_roots (A : ℤ[X]) (a : I → R) :
    totalValue (I:=I) A (rootPolynomial a)=∑ i, atValue A (a i) := by
  rw [totalValue,descend_roots]
  simp [totalForm,value_entry]

#print axioms obstruction_roots
#print axioms total_roots
end
end CunninghamChain.JonesEvenTrace
