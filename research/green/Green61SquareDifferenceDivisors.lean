import Green61CommonNeighbourCounts

/-! # Common neighbours at square sums inject into factors of the row difference -/

open Finset Green61CommonNeighbourCounts
open scoped Classical

namespace Green61SquareDifferenceDivisors

def hit (n a b : ℕ) := ∃ i ∈ Icc 1 n, i^2 = a+b

def gap (a c b : ℕ) := (c+b).sqrt - (a+b).sqrt

theorem factor {n a c b : ℕ} (lt : a < c) (left : hit n a b) (right : hit n c b) :
    0 < gap a c b ∧ gap a c b * ((c+b).sqrt + (a+b).sqrt) = c-a := by
  obtain ⟨p,_,hp⟩ := left
  obtain ⟨q,_,hq⟩ := right
  have pq : p < q := by
    by_contra! h
    have s := Nat.pow_le_pow_left h 2
    omega
  have rp : (a+b).sqrt = p := by simp only [←hp,pow_two,Nat.sqrt_eq]
  have rq : (c+b).sqrt = q := by simp only [←hq,pow_two,Nat.sqrt_eq]
  simp only [gap,rp,rq]
  refine ⟨Nat.sub_pos_of_lt pq,?_⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le pq.le
  have ac := Nat.sub_add_cancel lt.le
  simp only [Nat.add_sub_cancel_left]
  nlinarith [hp,hq]

theorem common_lt (B : Finset ℕ) {n a c : ℕ} (lt : a < c) :
    common B (hit n) a c ≤ (c-a).divisors.card := by
  apply card_le_card_of_injOn (gap a c)
  · intro b hb
    obtain ⟨left,right⟩ := (mem_filter.mp hb).2
    obtain ⟨_,eq⟩ := factor lt left right
    exact Nat.mem_divisors.mpr ⟨⟨_,eq.symm⟩,Nat.ne_of_gt (Nat.sub_pos_of_lt lt)⟩
  · intro b hb u hu eq
    obtain ⟨bl,br⟩ := (mem_filter.mp hb).2
    obtain ⟨ul,ur⟩ := (mem_filter.mp hu).2
    obtain ⟨pos,eb⟩ := factor lt bl br
    obtain ⟨_,eu⟩ := factor lt ul ur
    rw [←eq] at eu
    have sums := Nat.eq_of_mul_eq_mul_left pos (eb.trans eu.symm)
    have sb : (a+b).sqrt ≤ (c+b).sqrt := Nat.sqrt_le_sqrt (by omega)
    have su : (a+u).sqrt ≤ (c+u).sqrt := Nat.sqrt_le_sqrt (by omega)
    unfold gap at eq
    have root : (a+b).sqrt = (a+u).sqrt := by omega
    obtain ⟨p,_,hp⟩ := bl
    obtain ⟨q,_,hq⟩ := ul
    simp only [←hp,←hq,pow_two,Nat.sqrt_eq] at root
    subst q
    omega

theorem common_bound (B : Finset ℕ) {n a c : ℕ} (ne : a ≠ c) :
    common B (hit n) a c ≤ (Nat.dist a c).divisors.card := by
  rcases lt_or_gt_of_ne ne with less | greater
  · rw [Nat.dist_eq_sub_of_le less.le]
    exact common_lt B less
  · rw [Nat.dist_eq_sub_of_le_right greater.le]
    simpa only [common,and_comm] using common_lt (n:=n) B greater

#print axioms factor
#print axioms common_lt
#print axioms common_bound

end Green61SquareDifferenceDivisors
