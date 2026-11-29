import Green53PinnedShiftMoments
import Green53CommonOuterFlats

/-! # Bounding all translates inside a relatively independent pinned fibre -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53GrowingBasisCovers
local notation "F" => ZMod 2

theorem pinned_translates {n K : ℕ} {J : Type*} [DecidableEq J]
    (a : J → Cube n →ₗ[F] F) (P : Finset J) (N : Fin K → Finset J) (u c : J → F)
    (s t l : ℕ) (apart : ∀ i, Disjoint P (N i)) (length : ∀ i, (N i).card ≤ l)
    (free : relative_independence a P t) (H : Submodule F (Cube n))
    (dir : H ≤ (coordinate_map a P).ker)
    (budget : K * Nat.card H * l.choose t < 2^t * s.choose t) :
    ∃ x, ∀ h ∈ H, x+h∈cylinder a P u ∧ ∀ i, (agreeing_bits a (N i) c (x+h)).card < s := by
  classical
  let F₀ := cylinder a P u
  let bad (i : Fin K) := F₀.filter fun z => s≤(agreeing_bits a (N i) c z).card
  let d := s.choose t*2^t
  have row (i : Fin K) : (bad i).card*d ≤ F₀.card*l.choose t := by
    have a₁ := relative_row a P P (N i) u c t s t free (apart i) (by simp)
    exact (by simpa only [bad,d,F₀,Nat.mul_assoc] using a₁ : (bad i).card*d ≤ F₀.card*((N i).card.choose t)).trans
      (Nat.mul_le_mul_left _ (Nat.choose_le_choose t (length i)))
  have costs : (∑ i,(bad i).card)*d ≤ K*(F₀.card*l.choose t) := by
    rw [sum_mul]
    simpa using sum_le_sum (s:=univ) (fun i _ => row i)
  have pos : 0<F₀.card := by
    rw [show F₀.card=2^(n-P.card) from cylinder_count a P (relative_onto a P P t free (by simp)) u]
    positivity
  obtain ⟨x,hx,hgood⟩ := translate_avoids_union F₀ (H : Set (Cube n)).toFinset univ bad (by
    rw [show (H : Set (Cube n)).toFinset.card=Nat.card H by simp [Nat.card_eq_fintype_card]]
    apply Nat.lt_of_mul_lt_mul_right (a:=d)
    calc
      _ ≤ Nat.card H*(K*(F₀.card*l.choose t)) := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (Nat.card H) costs
      _ < _ := by simpa only [d,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_lt_mul_of_pos_left budget pos)
  refine ⟨x,fun h hh => ?_⟩
  have stay : x+h∈cylinder a P u := by
    change x∈cylinder a P u at hx
    simp only [cylinder,mem_filter,mem_univ,true_and] at hx ⊢
    intro j hj
    have hz : a j h=0 := congrFun (LinearMap.mem_ker.mp (dir hh)) ⟨j,hj⟩
    rw [map_add,hz,add_zero,hx j hj]
  exact ⟨stay,fun i => Nat.lt_of_not_ge fun badrow =>
    hgood h (Set.mem_toFinset.mpr hh) i (mem_univ _) (mem_filter.mpr ⟨stay,badrow⟩)⟩

end Green53GrowingBasisCovers

#print axioms Green53GrowingBasisCovers.pinned_translates
