import SierpinskiFixedFirstParameters

/-! # Exact count with a prescribed first denominator -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst

/-- Divisors of the square on the lower side of the pairing involution. -/
def lowerDivisors (A t : ℕ) : Finset ℕ :=
  (A^2).divisors.filter fun d ↦ d ≤ A ∧ t ∣ A+d

/-- Positive ordered completions with the stated first denominator. -/
def tails (n x : ℕ) : Set (ℕ × ℕ) :=
  {v | 0 < v.1 ∧ 0 < v.2 ∧ v.1 ≤ v.2 ∧
    (5:ℚ)/n=1/(x:ℚ)+1/(v.1:ℚ)+1/(v.2:ℚ)}

private def pair (A t d : ℕ) : ℕ × ℕ := ((A+d)/t,(A+A^2/d)/t)

private theorem other_congruence {A t d e : ℕ} (cop : t.Coprime A)
    (fac : d*e=A^2) (h : t ∣ A+d) : t ∣ A+e := by
  apply cop.dvd_of_dvd_mul_left
  rw [show A*(A+e)=(A+d)*e by nlinarith]
  exact dvd_mul_of_dvd_left h _

private theorem order_of_factor {A d e : ℕ} (fac : d*e=A^2) : d ≤ A ↔ d ≤ e := by
  constructor
  · intro small
    by_contra! bad
    have pos : 0 < d := by omega
    have lt := Nat.mul_lt_mul_of_pos_left bad pos
    nlinarith [Nat.mul_self_le_mul_self small]
  · intro ord
    by_contra! bad
    have lt := Nat.mul_self_lt_mul_self bad
    nlinarith [Nat.mul_le_mul_left d ord]

theorem exact_tail_count {n x t : ℕ} (hn : 0 < n) (hx : 0 < x) (ht : 0 < t)
    (residue : 5*x=n+t) (cop : t.Coprime (n*x)) :
    (tails n x).ncard=(lowerDivisors (n*x) t).card := by
  let A := n*x
  have hA : 0 < A := Nat.mul_pos hn hx
  have get {d : ℕ} (hd : d ∈ lowerDivisors A t) :=
    Finset.mem_filter.mp hd
  have eq : tails n x = ((lowerDivisors A t).image (pair A t) : Finset (ℕ × ℕ)) := by
    ext ⟨y,z⟩
    constructor
    · rintro ⟨hy,hz,yz,equ⟩
      have h := (completion_equation hn hx hy hz residue).mp equ
      obtain ⟨d,e,fac,ay,az⟩ := (square_parameters hA ht hy hz).mp h
      have mem : d ∈ lowerDivisors A t := by
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨e,fac.symm⟩,by positivity⟩,?_,⟨y,ay.symm⟩⟩
        apply (order_of_factor fac).mpr
        have := Nat.mul_le_mul_left t yz
        omega
      have pd : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (get mem).1).1 (pow_pos hA _)
      have quo : A^2/d=e := by rw [←fac,Nat.mul_div_cancel_left _ pd]
      exact Finset.mem_image.mpr ⟨d,mem,by simp [pair,quo,←ay,←az,Nat.mul_div_cancel_left _ ht]⟩
    · intro h
      obtain ⟨d,hd,eq⟩ := Finset.mem_image.mp h
      obtain ⟨dvd,small,cong⟩ := get hd
      let e := A^2/d
      have fac : d*e=A^2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp dvd).1
      have cong' := other_congruence cop fac cong
      have ay : t*y=A+d := by rw [← show (pair A t d).1=y from congrArg Prod.fst eq];exact Nat.mul_div_cancel' cong
      have az : t*z=A+e := by rw [← show (pair A t d).2=z from congrArg Prod.snd eq];exact Nat.mul_div_cancel' cong'
      have hy : 0 < y := by by_contra! bad; simp [Nat.le_zero.mp bad] at ay; omega
      have hz : 0 < z := by
        by_contra! bad
        rw [Nat.le_zero.mp bad,Nat.mul_zero] at az
        exact (Nat.add_pos_left hA e).ne' az.symm
      refine ⟨hy,hz,?_,(completion_equation hn hx hy hz residue).mpr
        ((square_parameters hA ht hy hz).mpr ⟨d,e,fac,ay,az⟩)⟩
      change y ≤ z
      apply Nat.le_of_mul_le_mul_left _ ht
      rw [ay,az]
      exact Nat.add_le_add_left ((order_of_factor fac).mp small) _
  rw [eq,Set.ncard_coe_finset]
  apply Finset.card_image_of_injOn
  intro d hd e he same
  have fy := congrArg Prod.fst same
  change (A+d)/t=(A+e)/t at fy
  have y1 := Nat.mul_div_cancel' (get hd).2.2
  have y2 := Nat.mul_div_cancel' (get he).2.2
  rw [fy] at y1
  exact Nat.add_left_cancel (y1.symm.trans y2)

end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.exact_tail_count
