import CunninghamJonesDiscriminantAnnulus
import CunninghamJonesDiscriminantPowers
import CunninghamJonesDiscriminantScale
import CunninghamJonesAuxiliaryEvaluation

/-! Near-linear lower bound for the even-constant irreducible Jones factor. -/
namespace CunninghamChain.JonesDiscriminant
open Polynomial Finset JonesDyadic
open scoped Polynomial

theorem jones_certificate {t j : ℕ} (ht : 3 ≤ t) (ho : Odd t) (hj : t < j)
    {A : ℤ[X]} (hA : EvenIrreducible t j A) {k : ℕ} (hk : 0 < k) :
    j*k*(t+1) ≤ j*k*A.natDegree +
      j*(A.natDegree+2*k^2+(A.natDegree+k)*(Nat.log 2 (A.natDegree+k)+1)) +
      (t+1)*(A.natDegree+k)*A.natDegree := by
  classical
  obtain ⟨ha,ia,dv,he⟩ := hA
  let f := Int.castRingHom ℂ
  let G := A.map f
  have dg : G.natDegree = A.natDegree := ha.natDegree_map _
  have simple := simple_complex_factor ha ia
  have enum : ∃ z : Fin A.natDegree → ℂ,Function.Injective z ∧ G.roots=univ.val.map z := by
    rw [←dg]
    exact enumerate_roots simple
  obtain ⟨z,zi,zr⟩ := enum
  have band (i : Fin A.natDegree) : 1 < ‖z i‖ ∧ ‖z i‖^j ≤ (2:ℝ)^(t+1) := by
    have m : z i ∈ G.roots := by rw [zr];exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩
    exact annulus ht ho ((isRoot_of_mem_roots m).dvd (Polynomial.map_dvd f dv))
  have ad : 0 < A.natDegree := Nat.pos_of_ne_zero fun h => ia.not_isUnit ((ha.natDegree_eq_zero.mp h) ▸ isUnit_one)
  obtain ⟨p,_,hp⟩ := univ.exists_max_image (fun i => ‖z i‖)
    (show (univ : Finset (Fin A.natDegree)).Nonempty from ⟨⟨0,ad⟩,mem_univ _⟩)
  have b := auxiliary_evaluation ha hk zi zr (band p).1.le (fun i => (band i).1.le)
    (fun i => hp i (mem_univ _))
  exact power_certificate (norm_nonneg _) (evaluation_lower (by omega) ho hj ⟨ha,ia,dv,he⟩) (band p).2 b

theorem near_linear_factor {H t j : ℕ} (hH : 1 ≤ H)
    (large : 2*(512*H^2)^2 ≤ t) (ho : Odd t) (slope : 256*H^2*(t+1) ≤ j) :
    ∃! A, EvenIrreducible t j A ∧ Irreducible (A.map (Int.castRingHom ℚ)) ∧
      H*(t+1) ≤ (H+1)*A.natDegree := by
  have h1 : 1 ≤ H^2 := Nat.one_le_pow _ _ hH
  have ht : 3 ≤ t := by nlinarith [Nat.mul_self_le_mul_self (show 512 ≤ 512*H^2 by omega)]
  have hj : t < j := by nlinarith [Nat.mul_le_mul_right (t+1) h1]
  obtain ⟨A,⟨ha,ir,half⟩,uniq⟩ := macroscopic_factor ht ho hj
  have size : (512*H^2)^2 ≤ A.natDegree := by omega
  obtain ⟨D,_,only⟩ := unique_even_irreducible (by omega : 0<t) ho (by omega : 0<j)
  refine ⟨A,⟨ha,ir,degree_from_certificate hH (by omega) size slope (fun k hk => jones_certificate ht ho hj ha hk)⟩,?_⟩
  intro B hB
  exact (only B hB.1).trans (only A ha).symm

#print axioms jones_certificate
#print axioms near_linear_factor
end CunninghamChain.JonesDiscriminant
