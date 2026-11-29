import CunninghamGrowingPrimeChoices

/-! A prime away from the affine resultants admits a root that keeps every
selected seed nonzero. -/
namespace CunninghamChain.GrowingDepth
open Finset

def badPrimes (A : Finset ℕ) (a c : ℕ) : Finset ℕ :=
  a.primeFactors ∪ A.biUnion fun j => (Nat.dist (a*j) c).primeFactors

theorem bad_card {A : Finset ℕ} {a c t : ℕ} (ap : 0<a) (al : a≤2^t)
    (cl : c≤2^t) (small : ∀ j∈A, a*j≤2^t) (apart : ∀ j∈A, a*j≠c) :
    (badPrimes A a c).card ≤ (A.card+1)*t := by
  have size (j : ℕ) (hj : j∈A) : (Nat.dist (a*j) c).primeFactors.card ≤ t := by
    apply divisor_budget (Nat.dist_pos_of_ne (apart j hj))
    have h := small j hj
    rcases le_total (a*j) c with le|ge
    · rw [Nat.dist_eq_sub_of_le le];omega
    · rw [Nat.dist_eq_sub_of_le_right ge];omega
  exact (card_union_le ..).trans ((Nat.add_le_add (divisor_budget ap al)
    (card_biUnion_le_card_mul A _ t size)).trans (by rw [Nat.add_mul,one_mul];omega))

theorem root_away {A : Finset ℕ} {a c p : ℕ} (hp : p.Prime) (ap : 0<a)
    (apart : ∀ j∈A, a*j≠c) (away : p∉badPrimes A a c) :
    ∃ r : ℕ, p ∣ a*r+c ∧ ∀ j∈A, ¬p∣r+j := by
  let _ : Fact p.Prime := ⟨hp⟩
  have unit : (a:ZMod p)≠0 := by
    intro z
    exact away (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp,
      (ZMod.natCast_eq_zero_iff ..).mp z,ap.ne'⟩))
  obtain ⟨r,hr⟩ := ZMod.natCast_zmod_surjective (-(c:ZMod p)/(a:ZMod p))
  have zero : (a:ZMod p)*r+c=0 := by rw [hr];field_simp;ring
  refine ⟨r,(ZMod.natCast_eq_zero_iff ..).mp (by push_cast;exact zero),?_⟩
  intro j hj dv
  have other := (ZMod.natCast_eq_zero_iff ..).mpr dv
  push_cast at other
  have eq : ((a*j:ℕ):ZMod p) = c := by
    push_cast
    linear_combination (a:ZMod p)*other-zero
  have same := (ZMod.natCast_eq_natCast_iff ..).mp eq
  have divides : p ∣ Nat.dist (a*j) c := by
    rcases le_total (a*j) c with le|ge
    · exact Nat.dist_eq_sub_of_le le ▸ (Nat.modEq_iff_dvd' le).mp same
    · exact Nat.dist_eq_sub_of_le_right ge ▸ (Nat.modEq_iff_dvd' ge).mp same.symm
  exact away (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,Nat.mem_primeFactors.mpr
    ⟨hp,divides,(Nat.dist_pos_of_ne (apart j hj)).ne'⟩⟩))

#print axioms bad_card
#print axioms root_away
end CunninghamChain.GrowingDepth
