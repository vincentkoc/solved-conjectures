import Green33MooreReflectedCap
import Green33MooreLeeCongruences
import Green33MooreLeeMoments

/-! In dimensions divisible by three, opposite translates put the whole
nonnegative cubic correction below its required second moment. -/
namespace Green33FiniteMoore
open Finset Green33Multiplicity Green33ReflectionRigidity Green33FifthDeficit
open Green33TopOrders Green33EvenOrderDefect Green33DilatedProfile Green33CrossDilation
open scoped Classical
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem third_exclusion (D : Finset G) (m : ℕ) (big : 3 ≤ m) (card : D.card=2*m+1)
    (p3 : m%3=0) (zero : (0:G)∈D) (st : reflectedPart D 0=D) (prof : exact D)
    (two : Function.Bijective (twice:G→G)) (size : 2*Fintype.card G=D.card^2+1) : False := by
  let T := D.image (fun x=>3 • x)
  let b := bit T
  let f (z:G) : ℤ := dilated D z
  let h (z:G) := f z+b z-2
  have cop : (Nat.card G).Coprime 3 := by rw [Nat.card_eq_fintype_card];exact moore_prime_to_three _ _ size
  have inj := cop.nsmul_right_bijective (G:=G) |>.1
  have tc : T.card=D.card := card_image_of_injective D inj
  have cm : (D.card:ℤ)=2*m+1 := by exact_mod_cast card
  have sz : 2*(Fintype.card G:ℤ)=(D.card:ℤ)^2+1 := by exact_mod_cast size
  have bm : (∑ z,b z)=(D.card:ℤ) := (bit_mass T).trans (by rw [tc])
  have fm : (∑ z,f z)=(D.card:ℤ)^2 := by
    have eq (z:G) : labeled D D (doubling G) z=dilated D z := double_count D z
    have M := labeled_mass D D (doubling G)
    simp only [eq,←pow_two] at M
    dsimp only [f];exact_mod_cast M
  have hm : (∑ z,h z)=(D.card:ℤ)-1 := by
    simp only [h,sum_sub_distrib,sum_add_distrib,fm,bm,sum_const,card_univ,nsmul_eq_mul]
    linarith
  have pos (z:G) : 0≤h z := by
    have raw := triple_law D prof inj z
    change (f z)%3=(2*D.card+((D.card:ℤ)-1)*bit D z-b z)%3 at raw
    rw [cm] at raw
    have nz : 0≤f z := Nat.cast_nonneg _
    have bz : 0≤b z := by dsimp only [b,bit];split <;> decide
    have m3 : (m:ℤ)%3=0 := by exact_mod_cast p3
    dsimp only [h]
    by_cases e:z∈D <;> simp [bit,e] at raw <;> omega
  have cap (z:G) : f z ≤ (m:ℤ)+1 := by
    by_cases zz:z=0
    · subst z;dsimp only [f];rw [dilated_zero prof st two.1 zero];simp
    have h := reflected_dilated_cap D prof st two.1 z zz
    dsimp only [f];exact_mod_cast (show dilated D z≤ m+1 by omega)
  have pt (z:G) : (f z-2)^2 ≤ ((m:ℤ)-1)*h z + b z := by
    have be : b z=0 ∨ b z=1 := by by_cases e:z∈T <;> simp [b,bit,e]
    have u : h z-2*b z≤(m:ℤ)-1 := by dsimp [h];have := cap z;omega
    have le := mul_le_mul_of_nonneg_right u (pos z)
    dsimp only [h] at le ⊢
    rcases be with e|e <;> rw [e] at le ⊢ <;> linarith only [le]
  have expand (z:G) : (f z-2)^2=(f z)^2-4*f z+4 := by ring
  have E : (∑ z,(f z)^2)=3*(D.card:ℤ)^2-4*D.card+2 := (lee_moments D st prof two zero size).1
  have total := sum_le_sum (s:=univ) (fun z _=>pt z)
  simp only [expand,sum_add_distrib,sum_sub_distrib,←mul_sum,E,fm,hm,bm,
    sum_const,card_univ,nsmul_eq_mul] at total
  rw [cm] at total sz
  have low : 3≤(m:ℤ) := by exact_mod_cast big
  nlinarith only [total,sz,low,sq_nonneg ((m:ℤ)-3)]

#print axioms third_exclusion
end Green33FiniteMoore
