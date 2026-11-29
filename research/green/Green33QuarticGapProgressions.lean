import Green33DefectResidues

/-! Prime progressions supplying fourth roots of each signed deficit. -/
namespace Green33SquareRootSieve
open Green33AbelianDefect

/-- Every square is a fourth power in a prime field of order 3 modulo 4. -/
theorem fourth_of_square {p:ℕ} [Fact p.Prime] (cls:p%4=3) {a:ZMod p} (sq:IsSquare a) :
    ∃ x:ZMod p,x^4=a := by
  obtain ⟨y,rfl⟩:=sq
  refine ⟨y^((p+1)/4),?_⟩
  rw [←pow_mul,show (p+1)/4*4=p+1 by omega,pow_succ,ZMod.pow_card]

/-- Minus one is a fourth power when the prime is one modulo eight. -/
theorem fourth_neg_one {p:ℕ} [Fact p.Prime] (cls:p%8=1) : ∃ x:ZMod p,x^4= -1 := by
  obtain ⟨y,hy⟩:=(ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega)
  have yn:y≠0:=by rintro rfl;simp at hy
  have ys:IsSquare y := by
    apply (FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n];omega) yn).mpr
    rw [ZMod.card,show p/2=4*(p/8) by omega,pow_mul,show y^4=1 by
      calc y^4=(y*y)^2:=by ring
           _=1:=by rw [←hy];norm_num,one_pow]
  obtain ⟨z,hz⟩:=ys
  exact ⟨z,by rw [hy,hz];ring⟩

private theorem square_all {H p:ℕ} (prime:p.Prime) (dv:splitMod H∣p+1) :
    ∀ j≤H+2,IsSquare (j:ZMod p) := by
  haveI:Fact p.Prime:=⟨prime⟩
  have mod8:8∣p+1:=dvd_trans (dvd_mul_right ..) dv
  have m8:p%8=7:=by omega
  have m4:p%4=3:=by omega
  have ne:p≠2:=by omega
  have base (r:ℕ) (pr:r.Prime) (le:r≤H+2):IsSquare (r:ZMod p) := by
    by_cases eq:r=2
    · subst r;exact_mod_cast (ZMod.exists_sq_eq_two_iff ne).mpr (Or.inr m8)
    haveI:Fact r.Prime:=⟨pr⟩
    have dr:r∣p+1:=dvd_trans ((Nat.dvd_factorial pr.pos le).trans (dvd_mul_left ..)) dv
    have rr:(p:ZMod r)= -1 := by
      have zero:= (ZMod.natCast_eq_zero_iff (p+1) r).mpr dr
      push_cast at zero
      exact eq_neg_of_add_eq_zero_left zero
    rcases pr.eq_two_or_odd with two|odd
    · contradiction
    by_cases m:r%4=3
    · apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three m4 m (by
        rintro rfl;have bad:p∣1:=(Nat.dvd_add_iff_right (dvd_refl p)).mpr dr;exact prime.not_dvd_one bad)).mpr
      rw [rr];exact fun sq=>ZMod.exists_sq_eq_neg_one_iff.mp sq m
    · have m1:r%4=1:=by omega
      apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one m1 ne).mp
      rw [rr];exact ZMod.exists_sq_eq_neg_one_iff.mpr m
  intro j
  induction j using Nat.strong_induction_on with
  | h a ih =>
    intro lim
    rcases le_or_gt a 1 with small|big
    · interval_cases a <;> simp
    by_cases pr:a.Prime
    · exact base a pr lim
    obtain ⟨b,c,bl,cl,eq⟩:=(Nat.not_prime_iff_exists_mul_eq big).mp pr
    rw [←eq,Nat.cast_mul]
    exact (ih b bl (bl.le.trans lim)).mul (ih c cl (cl.le.trans lim))

/-- At primes congruent to minus one modulo 8(H+2)!, every nonnegative
gap up to H+2 is a fourth power. -/
theorem fourth_bounded {H p:ℕ} (prime:p.Prime) (dv:splitMod H∣p+1)
    {j:ℕ} (small:j≤H+2) : ∃ x:ZMod p,x^4=j := by
  haveI:Fact p.Prime:=⟨prime⟩
  have mod8:8∣p+1:=dvd_trans (dvd_mul_right ..) dv
  exact fourth_of_square (by omega) (square_all prime dv j small)

#print axioms fourth_of_square
#print axioms fourth_neg_one
#print axioms fourth_bounded
end Green33SquareRootSieve
