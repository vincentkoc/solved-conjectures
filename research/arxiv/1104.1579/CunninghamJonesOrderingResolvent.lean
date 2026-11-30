import Erdos478ResolventSeparator
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta

/-! A permutation resolvent functorial in the coefficient ring, including polynomial parameters. -/
namespace CunninghamChain.JonesOrdering
open Finset Polynomial
open MvPolynomial (esymm esymmAlgEquiv)
noncomputable section
variable {n : ℕ}

abbrev Vars (n : ℕ) := MvPolynomial (Fin n) ℤ[X]

def weight (M : ℕ) (σ : Equiv.Perm (Fin n)) : Vars n :=
  ∑ i : Fin n, (M : Vars n)^i.val * MvPolynomial.X (σ i)

def universal (n M : ℕ) : Vars n :=
  ∏ σ : Equiv.Perm (Fin n), (MvPolynomial.C X-weight M σ)

theorem universal_symmetric (n M : ℕ) : (universal n M).IsSymmetric := by
  intro π
  have ren (σ : Equiv.Perm (Fin n)) : MvPolynomial.rename π (weight M σ)=weight M (π*σ) := by
    simp [weight,Equiv.Perm.mul_apply]
  simp only [universal,map_prod,map_sub,MvPolynomial.rename_C,ren]
  exact Equiv.prod_comp (Equiv.mulLeft π) (fun σ => MvPolynomial.C X-weight M σ)

def expression (n M : ℕ) : Vars n :=
  (esymmAlgEquiv (Fin n) ℤ[X] (Fintype.card_fin n)).symm ⟨_,universal_symmetric n M⟩

theorem express (n M : ℕ) :
    MvPolynomial.aeval (fun i : Fin n => esymm (Fin n) ℤ[X] (i.val+1)) (expression n M)=universal n M := by
  rw [←MvPolynomial.esymmAlgHom_apply]
  exact congrArg Subtype.val ((esymmAlgEquiv (Fin n) ℤ[X] (Fintype.card_fin n)).apply_symm_apply _)

variable {R S : Type*} [CommRing R] [CommRing S]

def signedCoeff (n : ℕ) (f : R[X]) (i : Fin n) := (-1:R)^(i.val+1)*f.coeff (n-(i.val+1))

def resolvent (n M : ℕ) (f : R[X]) : R[X] :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom (Int.castRingHom R))
    (fun i => C (signedCoeff n f i)) (expression n M)

theorem resolvent_map (n M : ℕ) (f : R[X]) (φ : R →+* S) :
    (resolvent n M f).map φ = resolvent n M (f.map φ) := by
  let h := Polynomial.mapRingHom φ
  change h (MvPolynomial.eval₂Hom _ _ _) = _
  rw [MvPolynomial.map_eval₂Hom]
  unfold resolvent
  congr 2
  · apply RingHom.ext
    intro v
    change (v.map (Int.castRingHom R)).map φ=v.map (Int.castRingHom S)
    rw [Polynomial.map_map]
    congr 1
    exact Subsingleton.elim _ _
  · funext i
    simp [h,signedCoeff]

def atRoots (r : Fin n → R) : Vars n →+* R[X] :=
  MvPolynomial.eval₂Hom (Polynomial.mapRingHom (Int.castRingHom R)) (fun i => C (r i))

theorem atRoots_weight (a : Fin n → R) (M : ℕ) (σ : Equiv.Perm (Fin n)) :
    atRoots a (weight M σ) = C (∑ i : Fin n, (M:R)^i.val*a (σ i)) := by
  simp [atRoots,weight]

theorem atRoots_universal (a : Fin n → R) (M : ℕ) :
    atRoots a (universal n M) = ∏ σ : Equiv.Perm (Fin n), (X-C (∑ i : Fin n, (M:R)^i.val*a (σ i))) := by
  simp [universal,atRoots_weight,show atRoots a (MvPolynomial.C X)=X by simp [atRoots]]

#print axioms resolvent_map
#print axioms atRoots_universal
end
end CunninghamChain.JonesOrdering
