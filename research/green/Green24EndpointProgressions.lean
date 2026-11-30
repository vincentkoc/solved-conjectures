import Green24EndpointWindowStability

/-! # Reconstructing an arithmetic progression from its four-point windows -/

namespace Green24EndpointProgressions

open Finset Green24AffineEndpointCount Green24EndpointRanks Green24EndpointWindowStability

def progression (u d : ℤ) (n : ℕ) : Finset ℤ := (range n).image fun i : ℕ => u+(i:ℤ)*d

theorem of_regular {A : Finset ℤ} (size : 4 ≤ A.card)
    (windows : ∀ i : ℕ, i+3 < A.card → Regular A i) :
    ∃ u d : ℤ, 0 < d ∧ A=progression u d A.card := by
  let u := entry A 0
  let d := entry A 1-u
  have step : 0 < d := sub_pos.mpr (entry_lt (by decide : 0 < 1) (by omega : 1 < A.card))
  have adjacent (k : ℕ) (bound : k+2 < A.card) :
      entry A (k+1)-entry A k = entry A (k+2)-entry A (k+1) := by
    by_cases inside : k+3 < A.card
    · exact (windows k inside).1
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      exact (windows t (by omega)).2
  have gap (k : ℕ) : k+1 < A.card → entry A (k+1)-entry A k = d := by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro bound
      exact (adjacent k bound).symm.trans (ih (by omega))
  have form (k : ℕ) : k < A.card → entry A k=u+(k:ℤ)*d := by
    induction k with
    | zero => simp [u]
    | succ k ih =>
      intro bound
      have g := gap k bound
      have p := ih (by omega)
      push_cast
      linarith
  refine ⟨u,d,step,Finset.ext fun z => ?_⟩
  constructor
  · intro h
    obtain ⟨i,hi,eq⟩ := indexed h
    exact mem_image.mpr ⟨i,mem_range.mpr hi,(form i hi).symm.trans eq⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [← form i (mem_range.mp hi)]
    exact entry_mem (mem_range.mp hi)

/-- A step divisible by three cannot attain the endpoint bound, since the
first adjacent pair of a nontrivial progression then requires an interior hit. -/
theorem primitive_step {u d : ℤ} {n : ℕ} (nd : 2 ≤ n) (pos : 0 < d)
    (closed : ∀ x ∈ progression u d n, ∀ z ∈ progression u d n,
        (z-x)%3=0 → third x z ∈ progression u d n) : d%3 ≠ 0 := by
  intro div
  have first : u ∈ progression u d n := mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩
  have next : u+d ∈ progression u d n := mem_image.mpr ⟨1,mem_range.mpr (by omega),by simp⟩
  have middle := closed _ first _ next (by omega)
  obtain ⟨i,_hi,hit⟩ := mem_image.mp middle
  change u+(i:ℤ)*d = third u (u+d) at hit
  unfold third at hit
  by_cases z : i=0
  · subst i; simp at hit; omega
  · have ir : (1:ℤ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    have ge := mul_le_mul_of_nonneg_right ir pos.le
    omega

theorem of_saturation {A : Finset ℤ} (size : 4 ≤ A.card) (eq : (copies A).card=(endpoints A).card) :
    ∃ u d : ℤ, 0 < d ∧ d%3 ≠ 0 ∧ A=progression u d A.card := by
  classical
  have dec := count_decomposition A
  have st := stability A
  have empty : (bad A).card=0 := by omega
  have win (i : ℕ) (bound : i+3 < A.card) : Regular A i := by
    by_contra miss
    have mem : i ∈ bad A := mem_filter.mpr ⟨mem_range.mpr (by omega),miss⟩
    have := card_pos.mpr ⟨i,mem⟩
    omega
  obtain ⟨u,d,pos,rep⟩ := of_regular size win
  have all := (saturates_iff A).mp eq
  have closed : ∀ x ∈ progression u d A.card, ∀ z ∈ progression u d A.card,
      (z-x)%3=0 → third x z ∈ progression u d A.card := by
    simpa only [← rep] using all
  exact ⟨u,d,pos,primitive_step (by omega) pos closed,rep⟩

end Green24EndpointProgressions

#print axioms Green24EndpointProgressions.progression
#print axioms Green24EndpointProgressions.of_regular
#print axioms Green24EndpointProgressions.primitive_step
#print axioms Green24EndpointProgressions.of_saturation
