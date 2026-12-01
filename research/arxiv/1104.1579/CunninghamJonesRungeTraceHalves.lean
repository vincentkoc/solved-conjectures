import CunninghamJonesRungePolynomials

/-! The integral half of a quadratic trace and its behavior at the real root of unity. -/
open Polynomial
namespace CunninghamChain.JonesRunge

noncomputable def half (k : ℕ) : ℤ[X] :=
  C (oddProduct (k+1))+C ((k:ℤ)+1)*X*truncation k

theorem twice_half (k : ℕ) :
    2*half k = truncation (k+1)+C (oddProduct (k+1)) := by
  simp only [half,truncation,map_mul,map_ofNat]
  ring

theorem switch_negative (q : ℕ) (h : (truncation q).eval (-1) ≤ -oddProduct q) :
    2*oddProduct (q+1)<(truncation (q+1)).eval (-1) := by
  simp only [truncation,oddProduct,eval_add,eval_mul,eval_C,eval_X]
  have le := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*((q:ℤ)+1) by positivity)
  nlinarith only [le,oddProduct_pos q]

theorem switch_positive (q : ℕ) (h : 2*oddProduct q < (truncation q).eval (-1)) :
    (truncation (q+1)).eval (-1) < -oddProduct (q+1) := by
  simp only [truncation,oddProduct,eval_add,eval_mul,eval_C,eval_X]
  have le := mul_lt_mul_of_pos_left h (show 0 < 2*((q:ℤ)+1) by positivity)
  nlinarith only [le,oddProduct_pos q]

theorem alternating (k : ℕ) : (truncation (2*k+1)).eval (-1) ≤ -oddProduct (2*k+1) := by
  induction k with
  | zero => norm_num [truncation,oddProduct]
  | succ k ih =>
    have h:=(switch_positive _ (switch_negative _ ih)).le
    convert h using 1 <;> congr 3

theorem half_at_neg_one {k : ℕ} (hk : 1 ≤ k) : (half k).eval (-1) ≠ 0 := by
  intro e
  have v:=congrArg (fun p : ℤ[X] => p.eval (-1)) (twice_half k)
  simp only [eval_mul,eval_ofNat,eval_add,eval_C,e,mul_zero] at v
  rcases Nat.even_or_odd k with ⟨u,hu⟩ | ⟨u,hu⟩
  · have hu' : u≠0 := by omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu'
    have h:=switch_positive _ (switch_negative _ (alternating a))
    rw [show k+1=(2*a+1+1)+1 by omega] at v
    omega
  · have h:=switch_negative _ (alternating u)
    rw [show k+1=(2*u+1)+1 by omega] at v
    have p:=oddProduct_pos (2*u+1+1)
    omega

theorem oddProduct_mod_two (q : ℕ) : (oddProduct q : ZMod 2)=1 := by
  induction q with
  | zero => decide
  | succ q ih =>
    push_cast [oddProduct]
    rw [ih]
    simp [show (2:ZMod 2)=0 by decide]

theorem truncation_mod_two (q : ℕ) :
    (truncation q).map (Int.castRingHom (ZMod 2))=1 := by
  cases q with
  | zero => simp [truncation]
  | succ q =>
    simp only [truncation,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      Int.coe_castRingHom,Int.cast_mul,Int.cast_ofNat,oddProduct_mod_two]
    simp [show (2:ZMod 2)=0 by decide]

theorem half_mod_two (k : ℕ) :
    (half k).map (Int.castRingHom (ZMod 2)) = 1+C ((k:ZMod 2)+1)*X := by
  simp only [half,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
    Int.coe_castRingHom,Int.cast_add,Int.cast_one, Int.cast_natCast,oddProduct_mod_two,C_1,
    truncation_mod_two,mul_one]

#print axioms half_at_neg_one
#print axioms half_mod_two
end CunninghamChain.JonesRunge
