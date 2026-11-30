import Green76ReplicatedStrongSeeds

/-! A fixed positive proportion of auxiliary points is necessary in hard
rectangle configurations at every sufficiently large size. -/

namespace Green76LinearAuxiliarySites

open Finset Green76 Green76TranslatedRectangleNets Green76ReplicatedStrongSeeds

/-- The exact strong-net obstruction statement from the pinned host. -/
def StrongObstruction : Prop :=
  ¬ ∃ k : ℕ, ∀ A : Finset Point, ∃ B ⊆ A, B.card ≤ A.card/2 ∧ HitsRichRectangles k A B

theorem witness (noStrong : StrongObstruction) {k : ℕ} (positive : 0 < k) :
    ∃ A : Finset Point, 0 < A.card ∧
      ∀ B ⊆ A, HitsRichRectangles k A B → A.card/2+1 ≤ B.card := by
  classical
  have fail : ¬ ∀ A : Finset Point, ∃ B ⊆ A, B.card ≤ A.card/2 ∧ HitsRichRectangles k A B :=
    fun h => noStrong ⟨k,h⟩
  obtain ⟨A,ha⟩ := not_forall.mp fail
  have lower (B : Finset Point) (sub : B ⊆ A) (hit : HitsRichRectangles k A B) :
      A.card/2+1 ≤ B.card := by
    by_contra! small
    exact ha ⟨B,sub,by omega,hit⟩
  have nz : 0 < A.card := by
    by_contra! bad
    have emp := card_eq_zero.mp (by omega : A.card=0)
    subst A
    have hit := hitsRichRectangles_self positive (∅ : Finset Point)
    simpa using lower ∅ (by simp) hit
  exact ⟨A,nz,lower⟩

/-- The finite inequality still forces linearly many outside points after
allowing a positive linear surplus above the half-size budget. -/
theorem linear_cost {n m b e : ℕ} (hm : 0 < m)
    (bound : n/m*(m/2+1) ≤ b + (m/2)*e) (large : 4*m*(m+1) ≤ n)
    (budget : 2*b ≤ n + n/(4*m)) : n ≤ 4*m*(m/2)*e := by
  have h := excess hm bound
  have surplus : 4*m*(n/(4*m)) ≤ n := Nat.mul_div_le n (4*m)
  have paid := Nat.mul_le_mul_left m budget
  nlinarith only [h,large,surplus,paid]

/-- For every fixed positive threshold there is a single block size
working for every input cardinality. Each large instance forces linear
auxiliary cost for all hitting sets of size at most half plus the stated slack. -/
theorem every_size (noStrong : StrongObstruction) {k : ℕ} (hk : 0 < k) :
    ∃ m : ℕ, 0 < m ∧ ∀ n, ∃ X : Finset Point, X.card=n ∧
      ∀ B, HitsRichRectangles k X B →
        (n/m*(m/2+1) ≤ B.card + m/2*(B \ X).card) ∧
        (4*m*(m+1) ≤ n → 2*B.card ≤ n+n/(4*m) → n ≤ 4*m*(m/2)*(B \ X).card) := by
  obtain ⟨A,nonempty,strong⟩ := witness noStrong hk
  refine ⟨A.card,nonempty,?_⟩
  intro n
  obtain ⟨X,sized,bound⟩ := finite_bound A strong n
  refine ⟨X,sized,?_⟩
  intro B hit
  have h := bound B hit
  simp only [Nat.add_sub_cancel] at h
  exact ⟨h,linear_cost nonempty h⟩

end Green76LinearAuxiliarySites

#print axioms Green76LinearAuxiliarySites.StrongObstruction
#print axioms Green76LinearAuxiliarySites.witness
#print axioms Green76LinearAuxiliarySites.linear_cost
#print axioms Green76LinearAuxiliarySites.every_size
