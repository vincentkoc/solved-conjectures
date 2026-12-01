import FormalConjectures.Wikipedia.EulerBrick
import EulerBrickSquareSumCliques

/-! At primes for which two is a nonsquare, the unit sides inject into a square-sum clique. -/

open Finset
namespace EulerBrick.Height

def unitSides {n : ℕ} (s : Fin n → ℕ+) (p : ℕ) : Finset (Fin n) :=
  univ.filter fun i => ¬p ∣ (s i:ℕ)

private theorem unit_field_bound {ι : Type*} [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {S : Finset ι} (v : ι → ZMod p) (cong : p%8=3 ∨ p%8=5)
    (units : ∀ i ∈ S, v i ≠ 0)
    (paired : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsSquare ((v i)^2+(v j)^2))
    (large : 3 ≤ S.card) : ((S.card:ℤ)-3)^2+S.card ≤ p := by
  classical
  let f (i : ι) := (v i)^2
  have ns : ¬ IsSquare (2:ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  have inj : Set.InjOn f S := by
    intro i hi j hj eq
    by_contra ne
    have sqr := paired i hi j hj ne
    have fi : f i ≠ 0 := pow_ne_zero _ (units i hi)
    change IsSquare (f i+f j) at sqr
    rw [←eq,←two_mul] at sqr
    have div := sqr.div (IsSquare.sq (v i))
    exact ns (by simpa [show (v i)^2 = f i from rfl,fi] using div)
  have count : (S.image f).card=S.card := card_image_of_injOn inj
  have pairs : ∀ a ∈ S.image f, ∀ b ∈ S.image f, a ≠ b → IsSquare (a+b) := by
    rintro _ ha _ hb ne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact paired i hi j hj (fun eq => ne (congrArg f eq))
  have b := square_sum_clique (F:=ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega) _ pairs
    (count.symm ▸ large)
  simpa only [count,ZMod.card] using b

/-- All sides in S have a common divisor d; count the quotients coprime to p. -/
theorem normalized_clique_bound {n p d : ℕ} {s : Fin n → ℕ+} (brick : IsEulerHyperBrick n s)
    (hp : p.Prime) (cong : p%8=3 ∨ p%8=5) (dp : 0<d) {S : Finset (Fin n)}
    (divides : ∀ i ∈ S, d ∣ (s i:ℕ)) (units : ∀ i ∈ S, ¬ p ∣ (s i:ℕ)/d) (large : 3 ≤ S.card) :
    ((S.card:ℤ)-3)^2+S.card ≤ p := by
  let : Fact p.Prime := ⟨hp⟩
  apply unit_field_bound (fun i => (((s i:ℕ)/d:ℕ):ZMod p)) cong _ _ large
  · exact fun i hi z => units i hi ((ZMod.natCast_eq_zero_iff _ _).mp z)
  intro i hi j hj different
  obtain ⟨r,h⟩ := brick different
  have eq := congrArg (fun z : ℕ+ => (z:ℕ)) h
  change (s i:ℕ)^2+(s j:ℕ)^2=(r:ℕ)*(r:ℕ) at eq
  have left := Nat.mul_div_cancel' (divides i hi)
  have right := Nat.mul_div_cancel' (divides j hj)
  have total : d^2*(((s i:ℕ)/d)^2+((s j:ℕ)/d)^2)=(r:ℕ)^2 := by
    rw [mul_add,←mul_pow,←mul_pow,left,right,eq,pow_two]
  have dr : d ∣ (r:ℕ) := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp ⟨_,total.symm⟩
  have cancel := Nat.mul_div_cancel' dr
  have reduced : ((s i:ℕ)/d)^2+((s j:ℕ)/d)^2=((r:ℕ)/d)*((r:ℕ)/d) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos dp 2)
    rw [total,←sq,←mul_pow,cancel]
  refine ⟨(((r:ℕ)/d:ℕ):ZMod p),?_⟩
  exact_mod_cast congrArg (fun z : ℕ => (z : ZMod p)) reduced

/-- If at least three sides are units modulo p, their number m satisfies (m−3)²+m ≤ p. -/
theorem unit_clique_bound {n p : ℕ} {s : Fin n → ℕ+} (brick : IsEulerHyperBrick n s)
    (hp : p.Prime) (cong : p%8=3 ∨ p%8=5) (large : 3 ≤ (unitSides s p).card) :
    (((unitSides s p).card:ℤ)-3)^2 + (unitSides s p).card ≤ p :=
  normalized_clique_bound (d:=1) brick hp cong (by decide) (fun _ _ => one_dvd _)
    (fun _ hi => by simpa using (mem_filter.mp hi).2) large

#print axioms EulerBrick.Height.normalized_clique_bound
#print axioms EulerBrick.Height.unit_clique_bound
end EulerBrick.Height
