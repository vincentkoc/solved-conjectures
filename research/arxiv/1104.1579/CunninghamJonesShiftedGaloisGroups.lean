import CunninghamJonesJointFactorCertificate
import CunninghamJonesJointRestrictions
import CunninghamJonesExponentialGalois

/-! For every finite set of even shifts, one unary specialization input gives the full product of symmetric groups. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesMonodromy JonesOrdering Filter MulAction
open scoped Classical
noncomputable section

def shiftedJones (n t k : ℕ) := (jonesSumPolynomial (jonesConstant (t+2*k)) n).map (Int.castRingHom ℚ)

theorem eventual_joint_rank (specialize : unarySpecialization) {n : ℕ} (hn : 1<n) (A : Finset ℕ) :
    ∀ᶠ t : ℕ in atTop, Odd t →
      Module.finrank ℚ (∏ k∈A,shiftedJones n t k).SplittingField=n.factorial^A.card := by
  rcases A.eq_empty_or_nonempty with rfl|nonempty
  · apply Eventually.of_forall
    intro t _
    rw [Finset.prod_empty,Finset.card_empty,pow_zero,splitting_rank_eq_card]
    exact Nat.card_unique
  obtain ⟨M,H,_,mh,dv,mr,degree,pb⟩ := joint_factor_certificate hn A nonempty
  have ir := specialize H (degree ▸ pow_pos (Nat.factorial_pos n) _) pb
  filter_upwards [ir] with t good
  intro odd
  let j := evalRingHom ((2:ℚ)^t)
  have all := mapped_bank_bounds j (show 0<n by omega) A
  have divides : H.map j∣(resolvent (A.card*n) M (shiftedBank n A)).map j :=
    _root_.map_dvd (Polynomial.mapRingHom j) dv
  have rm := mr.map j
  rw [resolvent_map] at divides rm
  have lo := ordering_factor_degree_le all.1 all.2.1 rm good divides
  rw [mh.natDegree_map,degree] at lo
  have eq : (shiftedBank n A).map j=∏ k∈A,shiftedJones n t k := specialized_bank odd n A
  rw [←eq]
  exact le_antisymm all.2.2 lo

def rootRestrictions (n t : ℕ) (A : Finset ℕ) :
    (∏ k∈A,shiftedJones n t k).Gal →* ((i : A) → Equiv.Perm
      ((shiftedJones n t i).rootSet (shiftedJones n t i).SplittingField)) :=
  MonoidHom.pi (fun i => (toPermHom (shiftedJones n t i).Gal _).comp
    (Gal.restrictDvd (Finset.dvd_prod_of_mem (shiftedJones n t) i.2)))

theorem eventual_joint_symmetric (specialize : unarySpecialization) {n : ℕ} (hn : 1<n) (A : Finset ℕ) :
    ∀ᶠ t : ℕ in atTop, Odd t → Function.Bijective (rootRestrictions n t A) ∧
      Module.finrank ℚ (∏ k∈A,shiftedJones n t k).SplittingField=n.factorial^A.card := by
  obtain ⟨T,big⟩ := eventually_atTop.mp (eventually_full_jones_galois specialize hn)
  filter_upwards [eventually_ge_atTop T,eventual_joint_rank specialize hn A] with t ht order
  intro odd
  let f := shiftedJones n t
  have shape (k : ℕ) : (f k).Monic ∧ (f k).natDegree=n := by
    have h := integral_shift_shape (show 0<n by omega) k
    rw [show f k=(shiftedPencil n k).map (evalRingHom ((2:ℚ)^t)) from (specialized_shift odd n k).symm]
    exact ⟨h.1.map _,(h.1.natDegree_map _).trans h.2⟩
  have joint := jointRestriction_bijective f A (monic_prod_of_monic _ _ (fun k _ => (shape k).1)).ne_zero
    (fun k _ => (shape k).2.le) (order odd)
  have all (i : A) : Function.Bijective (toPermHom (f i).Gal ((f i).rootSet (f i).SplittingField)) :=
    (big (t+2*i.val) (by omega) (odd.add_even (even_two.mul_right i.val))).1
  have bij : Function.Bijective (fun z : (i : A) → (f i).Gal =>
      fun i : A => toPermHom (f i).Gal ((f i).rootSet (f i).SplittingField) (z i)) := by
    constructor
    · intro a b eq
      funext i
      exact (all i).1 (congrFun eq i)
    · intro a
      choose z hz using fun i => (all i).2 (a i)
      exact ⟨z,funext hz⟩
  exact ⟨bij.comp joint,order odd⟩

#print axioms eventual_joint_rank
#print axioms eventual_joint_symmetric
end
end CunninghamChain.JonesJointFields
