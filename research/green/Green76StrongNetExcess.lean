import Green76LinearAuxiliarySites

/-! Every positive strong-net excess occurs at some finite input size. -/

namespace Green76StrongNetExcess

open Finset Green76 Green76TranslatedRectangleNets Green76LinearAuxiliarySites
  Green76ReplicatedStrongSeeds

/-- Minimum size of a hitting set chosen from the input. -/
noncomputable def minimum (k : ℕ) (A : Finset Point) :=
  sInf {n : ℕ | ∃ B ⊆ A, B.card=n ∧ HitsRichRectangles k A B}

theorem optimal {k : ℕ} (hk : 0 < k) (A : Finset Point) :
    ∃ B ⊆ A, B.card=minimum k A ∧ HitsRichRectangles k A B := by
  apply Nat.sInf_mem (s := {n : ℕ | ∃ B ⊆ A, B.card=n ∧ HitsRichRectangles k A B})
  exact ⟨_,A,Subset.rfl,rfl,hitsRichRectangles_self hk A⟩

theorem minimal {k : ℕ} {A B : Finset Point} (sub : B ⊆ A) (hit : HitsRichRectangles k A B) :
    minimum k A ≤ B.card := Nat.sInf_le ⟨B,sub,rfl,hit⟩

/-- Restoring one input point requires at most one more strong net point. -/
theorem restore {k : ℕ} (hk : 0 < k) (A : Finset Point) (x : Point) (hx : x ∈ A) :
    minimum k A ≤ minimum k (A.erase x)+1 := by
  classical
  obtain ⟨B,sub,card,hit⟩ := optimal hk (A.erase x)
  have cover : HitsRichRectangles k A (insert x B) := by
    intro a b rich
    by_cases h : x ∈ Set.Icc a b
    · exact ⟨x,mem_insert_self _ _,h⟩
    · have eq : ((A.erase x).filter fun y => y ∈ Set.Icc a b) =
          A.filter fun y => y ∈ Set.Icc a b := by
        ext y
        by_cases e : y=x <;> simp_all
      obtain ⟨y,hy,inside⟩ := hit a b (eq ▸ rich)
      exact ⟨y,mem_insert_of_mem hy,inside⟩
  have inc : insert x B ⊆ A := insert_subset hx (sub.trans (erase_subset _ _))
  exact (minimal inc cover).trans ((card_insert_le _ _).trans_eq (by rw [card]))

theorem unbounded (noStrong : StrongObstruction) {k : ℕ} (hk : 0 < k) (d : ℕ) :
    ∃ A : Finset Point, A.card+d ≤ 2*minimum k A := by
  obtain ⟨S,pos,hard⟩ := witness noStrong hk
  obtain ⟨A,size,forced⟩ := finite_bound S hard (d*S.card)
  obtain ⟨B,sub,card,hit⟩ := optimal hk A
  have h := forced B hit
  have q : d*(S.card/2+1) ≤ minimum k A := by
    simpa [Nat.mul_div_cancel _ pos,sdiff_eq_empty_iff_subset.mpr sub,card] using h
  have odd : S.card+1 ≤ 2*(S.card/2+1) := by omega
  refine ⟨A,?_⟩
  rw [size]
  calc
    d*S.card+d = d*(S.card+1) := by ring
    _ ≤ d*(2*(S.card/2+1)) := Nat.mul_le_mul_left d odd
    _ = 2*(d*(S.card/2+1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ q

/-- At the least cardinality reaching a prescribed positive excess,
deletion of one input point forces the excess to be exactly that integer. -/
theorem realize (noStrong : StrongObstruction) {k : ℕ} (hk : 0 < k) (d : ℕ) (hd : 0 < d) :
    ∃ A : Finset Point, A.card+d = 2*minimum k A := by
  classical
  let P (n : ℕ) := ∃ A : Finset Point, A.card=n ∧ A.card+d ≤ 2*minimum k A
  have hP : ∃ n, P n := by
    obtain ⟨A,h⟩ := unbounded noStrong hk d
    exact ⟨_,A,rfl,h⟩
  obtain ⟨A,sz,reached⟩ := Nat.find_spec hP
  have pos : 0 < A.card := by
    obtain ⟨B,sub,card,_⟩ := optimal hk A
    have := card_le_card sub
    omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have erased := card_erase_of_mem hx
  have fail := Nat.find_min hP (show (A.erase x).card < Nat.find hP by omega)
  have low : 2*minimum k (A.erase x) < (A.erase x).card+d := by
    by_contra! bad
    exact fail ⟨A.erase x,rfl,bad⟩
  have step := restore hk A x hx
  exact ⟨A,by omega⟩

end Green76StrongNetExcess

#print axioms Green76StrongNetExcess.minimum
#print axioms Green76StrongNetExcess.optimal
#print axioms Green76StrongNetExcess.minimal
#print axioms Green76StrongNetExcess.restore
#print axioms Green76StrongNetExcess.unbounded
#print axioms Green76StrongNetExcess.realize
