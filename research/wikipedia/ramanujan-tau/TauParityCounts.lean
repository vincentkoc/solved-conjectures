import TauVanishingSupport

/-! # Counting the parity of a prime exponent -/

open Finset
namespace RamanujanTau.ZeroDensity

noncomputable def goodSet (P : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical exact (Icc 1 X).filter (EvenAt P)

@[simp] theorem mem_goodSet {P : Set ℕ} {X n : ℕ} :
    n ∈ goodSet P X ↔ 0 < n ∧ n ≤ X ∧ EvenAt P n := by
  classical
  simp [goodSet, and_assoc, Nat.succ_le_iff]

lemma evenAt_insert (P : Set ℕ) (p n : ℕ) :
    EvenAt (insert p P) n ↔ Even (n.factorization p) ∧ EvenAt P n := by
  simp [EvenAt]

lemma multiply_new_prime {P : Set ℕ} {p n : ℕ} (hp : p.Prime) (hnew : p ∉ P)
    (hn : 0 < n) : EvenAt P (p*n) ↔ EvenAt P n := by
  have eq (q) (hq : q ∈ P) : (p*n).factorization q = n.factorization q := by
    rw [Nat.factorization_mul hp.ne_zero hn.ne', Finsupp.add_apply, hp.factorization]
    simp [Finsupp.single_eq_of_ne (show q ≠ p from fun e => hnew (e ▸ hq))]
  exact ⟨fun H q hq => eq q hq ▸ H q hq,fun H q hq => (eq q hq).symm ▸ H q hq⟩

lemma exponent_succ {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (p*n).factorization p = n.factorization p + 1 := by
  simp [Nat.factorization_mul hp.ne_zero hn.ne', hp.factorization_self, Nat.add_comm]

/-- Inserting p divides previously admissible numbers into those with even exponent and
p times those with even exponent. The identity is exact at every cutoff. -/
theorem good_count_insert {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hnew : p ∉ P) (X : ℕ) :
    (goodSet P X).card = (goodSet (insert p P) X).card + (goodSet (insert p P) (X/p)).card := by
  classical
  let A := goodSet (insert p P) X
  let B := (goodSet (insert p P) (X/p)).image (p * ·)
  have hinj : Function.Injective (p * ·) := fun _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
  have union_eq : goodSet P X = A ∪ B := by
    ext n
    constructor
    · intro hn
      obtain ⟨hpos,hle,hP⟩ := mem_goodSet.mp hn
      apply mem_union.mpr
      by_cases e : Even (n.factorization p)
      · exact Or.inl (mem_goodSet.mpr ⟨hpos,hle,(evenAt_insert P p n).mpr ⟨e,hP⟩⟩)
      · have hd : p ∣ n := by
          by_contra h
          exact e (by simp [Nat.factorization_eq_zero_of_not_dvd h])
        obtain ⟨k,rfl⟩ := hd
        have hk : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hpos
        rw [exponent_succ hp hk,Nat.even_add_one,not_not] at e
        exact Or.inr (mem_image.mpr ⟨k,mem_goodSet.mpr ⟨hk,(Nat.le_div_iff_mul_le hp.pos).mpr (by
          simpa [Nat.mul_comm] using hle),(evenAt_insert P p k).mpr
          ⟨e,(multiply_new_prime hp hnew hk).mp hP⟩⟩,rfl⟩)
    · intro hm
      rcases mem_union.mp hm with ha | hb
      · obtain ⟨hn,hx,he⟩ := mem_goodSet.mp ha
        exact mem_goodSet.mpr ⟨hn,hx,((evenAt_insert P p n).mp he).2⟩
      · obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
        obtain ⟨hk0,hkx,hkP⟩ := mem_goodSet.mp hk
        exact mem_goodSet.mpr ⟨Nat.mul_pos hp.pos hk0,
          by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp.pos).mp hkx,
          (multiply_new_prime hp hnew hk0).mpr ((evenAt_insert P p k).mp hkP).2⟩
  have hdis : Disjoint A B := by
    apply disjoint_left.mpr
    rintro n hn ha
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
    have h := ((evenAt_insert P p _).mp (mem_goodSet.mp hn).2.2).1
    rw [exponent_succ hp (mem_goodSet.mp hk).1, Nat.even_add_one] at h
    exact h (((evenAt_insert P p _).mp (mem_goodSet.mp hk).2.2).1)
  rw [union_eq,card_union_of_disjoint hdis]
  simp [A,B,card_image_of_injective _ hinj]

#print axioms RamanujanTau.ZeroDensity.mem_goodSet
#print axioms RamanujanTau.ZeroDensity.evenAt_insert
#print axioms RamanujanTau.ZeroDensity.multiply_new_prime
#print axioms RamanujanTau.ZeroDensity.exponent_succ
#print axioms RamanujanTau.ZeroDensity.good_count_insert
end RamanujanTau.ZeroDensity
