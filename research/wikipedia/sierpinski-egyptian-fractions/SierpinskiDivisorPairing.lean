import SierpinskiOrderedDivisorCount

/-! # Counting both sides of the square-divisor pairing -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst
open Finset

def eligible (A t : ℕ) : Finset ℕ :=
  (A^2).divisors.filter fun d ↦ t ∣ A+d

private theorem flip {A t d : ℕ} (cop : t.Coprime A) (mem : d ∈ eligible A t) :
    A^2/d ∈ eligible A t := by
  obtain ⟨dvd,cong⟩ := mem_filter.mp mem
  obtain ⟨dvd,nz⟩ := Nat.mem_divisors.mp dvd
  have eq := Nat.mul_div_cancel' dvd
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨d,by rw [Nat.mul_comm];exact eq.symm⟩,nz⟩,?_⟩
  apply cop.dvd_of_dvd_mul_left
  have calcEq : A*(A+A^2/d)=(A+d)*(A^2/d) := by nlinarith
  rw [calcEq]
  exact dvd_mul_of_dvd_left cong _

private theorem side {A d : ℕ} (ha : 0 < A) (dvd : d ∣ A^2) :
    (d < A ↔ A < A^2/d) ∧ (A < d ↔ A^2/d < A) := by
  have eq := Nat.mul_div_cancel' dvd
  constructor
  · constructor
    · intro h
      by_contra! bad
      have h' := Nat.mul_le_mul_left d bad
      nlinarith [Nat.mul_lt_mul_of_pos_right h ha]
    · intro h
      by_contra! bad
      have h' := Nat.mul_le_mul_right (A^2/d) bad
      nlinarith [Nat.mul_lt_mul_of_pos_left h ha]
  · constructor
    · intro h
      by_contra! bad
      have h' := Nat.mul_le_mul_left d bad
      nlinarith [Nat.mul_lt_mul_of_pos_right h ha]
    · intro h
      by_contra! bad
      have h' := Nat.mul_le_mul_right (A^2/d) bad
      nlinarith [Nat.mul_lt_mul_of_pos_left h ha]

theorem twice_lower {A t : ℕ} (ha : 0 < A) (cop : t.Coprime A) :
    2*(lowerDivisors A t).card=(eligible A t).card+if t ∣ 2*A then 1 else 0 := by
  let D := eligible A t
  let L := D.filter (· < A)
  let U := D.filter (A < ·)
  let E := D.filter (· = A)
  have prop {d : ℕ} (hd : d ∈ D) := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  have inv {d : ℕ} (hd : d ∈ D) : A^2/(A^2/d)=d := by
    have pos := Nat.div_pos (Nat.le_of_dvd (pow_pos ha _) (prop hd)) (Nat.pos_of_dvd_of_pos (prop hd) (pow_pos ha _))
    exact Nat.div_eq_of_eq_mul_left pos (Nat.mul_div_cancel' (prop hd)).symm
  have same : L.card=U.card := by
    apply card_nbij' (fun d ↦ A^2/d) (fun d ↦ A^2/d)
    · intro d hd
      obtain ⟨mem,lt⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨flip cop mem,(side ha (prop mem)).1.mp lt⟩
    · intro d hd
      obtain ⟨mem,lt⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨flip cop mem,(side ha (prop mem)).2.mp lt⟩
    · exact fun d hd ↦ inv (mem_filter.mp hd).1
    · exact fun d hd ↦ inv (mem_filter.mp hd).1
  have diag : E.card=if t ∣ 2*A then 1 else 0 := by
    have dv : A ∣ A^2 := by exact ⟨A,by ring⟩
    by_cases h : t ∣ 2*A
    · have he : E={A} := by
        ext d
        by_cases eq : d=A
        · subst d; simp [E,D,eligible,dv,ha.ne',←two_mul,h]
        · simp [E,eq]
      simp [he,h]
    · have he : E=∅ := by
        ext d
        by_cases eq : d=A
        · subst d; simp [E,D,eligible,dv,ha.ne',←two_mul,h]
        · simp [E,eq]
      simp [he,h]
  have lower : lowerDivisors A t=L ∪ E := by
    ext d
    simp only [lowerDivisors,L,E,D,eligible,mem_filter,mem_union]
    grind
  have full : D=(L ∪ E) ∪ U := by
    ext d
    simp only [L,E,U,mem_union,mem_filter]
    grind
  have dis1 : Disjoint L E := disjoint_left.mpr fun d h1 h2 ↦ (mem_filter.mp h1).2.ne (mem_filter.mp h2).2
  have dis2 : Disjoint (L ∪ E) U := by
    rw [←lower]
    apply disjoint_left.mpr
    exact fun d h1 h2 ↦ (mem_filter.mp h2).2.not_ge (mem_filter.mp h1).2.1
  have tot := congrArg Finset.card full
  rw [card_union_of_disjoint dis2,card_union_of_disjoint dis1] at tot
  rw [lower,card_union_of_disjoint dis1]
  change 2*(L.card+E.card)=D.card+_
  omega

end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.twice_lower
