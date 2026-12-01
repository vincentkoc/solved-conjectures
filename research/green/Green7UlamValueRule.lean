import FormalConjectures.GreensOpenProblems.«7»

/-! A value-based membership rule for the classical greedy Ulam sequence. -/

namespace Green7UlamValueRule

open Erdos342

theorem increasing {a : ℕ → ℕ} (h : IsUlamSequence a) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => rw [h.1,h.2.1]; decide
  | succ i => exact (h.2.2 (i+2) (by omega)).1

theorem positive {a : ℕ → ℕ} (h : IsUlamSequence a) (i : ℕ) : 0 < a i := by
  have hh := (increasing h).monotone (Nat.zero_le i)
  rw [h.1] at hh
  omega

def Summand (S : Set ℕ) (m x : ℕ) : Prop :=
  0 < x ∧ x < m-x ∧ x ∈ S ∧ m-x ∈ S

theorem unique_iff_value {a : ℕ → ℕ} (h : IsUlamSequence a) {i m : ℕ} (hm : m ≤ a i) :
    UniqueUlamSum a i m ↔ ∃! x : ℕ, Summand (Set.range a) m x := by
  have inc := increasing h
  have indices {x : ℕ} (hx : Summand (Set.range a) m x) :
      ∃ j k : ℕ, j < k ∧ k < i ∧ m = a j+a k ∧ a j = x := by
    obtain ⟨xp,lt,⟨j,hj⟩,⟨k,hk⟩⟩ := hx
    refine ⟨j,k,inc.lt_iff_lt.mp (by omega),inc.lt_iff_lt.mp (by omega),by omega,hj⟩
  have values {j k : ℕ} (lt : j<k) (sm : m=a j+a k) : Summand (Set.range a) m (a j) := by
    have ey : m-a j=a k := by omega
    exact ⟨positive h j,ey ▸ inc lt,⟨j,rfl⟩,⟨k,ey.symm⟩⟩
  constructor
  · rintro ⟨⟨j,k⟩,⟨lt,_,sm⟩,unique⟩
    refine ⟨a j,values lt sm,?_⟩
    intro x hx
    obtain ⟨b,c,hbc,hci,he,eb⟩ := indices hx
    have eq := unique (b,c) ⟨hbc,hci,he⟩
    have ej : b=j := congrArg Prod.fst eq
    simp only [← eb,ej]
  · rintro ⟨x,hx,unique⟩
    obtain ⟨j,k,lt,lti,sm,ej⟩ := indices hx
    refine ⟨(j,k),⟨lt,lti,sm⟩,?_⟩
    rintro ⟨b,c⟩ ⟨bc,_,he⟩
    have eb := unique _ (values bc he)
    have eqb := inc.injective (eb.trans ej.symm)
    apply Prod.ext eqb
    change c=k
    apply inc.injective
    change b=j at eqb
    change m=a b+a c at he
    rw [eqb] at he
    omega

theorem membership_rule {a : ℕ → ℕ} (h : IsUlamSequence a) {m : ℕ} (hm : 2 < m) :
    m ∈ Set.range a ↔ ∃! x : ℕ, Summand (Set.range a) m x := by
  have inc := increasing h
  have ex : ∃ j, m ≤ a j := ⟨m,inc.id_le _⟩
  let i := Nat.find ex
  have hi : m ≤ a i := Nat.find_spec ex
  have hi2 : 2 ≤ i := by
    by_contra! hn
    interval_cases i <;> simp_all [h.1,h.2.1] <;> omega
  obtain ⟨_,hu,hmin⟩ := h.2.2 i hi2
  rw [← unique_iff_value h hi]
  constructor
  · rintro ⟨j, rfl⟩
    have eq : i=j := le_antisymm (Nat.find_min' ex le_rfl) (inc.le_iff_le.mp hi)
    simpa only [eq] using hu
  · intro hs
    refine ⟨i,?_⟩
    by_contra hn
    have lt : a (i-1) < m := by
      by_contra! he
      have := Nat.find_min' ex he
      change i ≤ i-1 at this
      omega
    exact hmin m lt (by omega) hs

end Green7UlamValueRule
