import CunninghamJonesDiscriminantBankShape
import CunninghamJonesSquareRootAtInfinity
import CunninghamJonesIntegralSquareGaps

/-! Runge's polynomial-part estimate excludes every even nonempty discriminant relation eventually. -/
namespace CunninghamChain.JonesDiscriminantRank
open Polynomial Finset Filter JonesQuadraticShifts
open scoped Classical
noncomputable section

def actualDisc (n t k : ℕ) : ℤ := (jonesSumPolynomial (jonesConstant (t+2*k)) n).discr

theorem actual_bank {n t : ℕ} (hn : 1<n) (odd : Odd t) (A : Finset ℕ) :
    (discBank n A).eval ((2:ℚ)^t)=((∏ k ∈ A,actualDisc n t k : ℤ):ℚ) := by
  simp only [discBank,eval_prod,Int.cast_prod]
  apply prod_congr rfl
  intro k _
  rw [actual_disc odd,actualDisc,signed_eq_discr ((jonesSumPolynomial_shape _ n).2 (by omega))
    (jonesSumPolynomial_shape _ n).1 (by omega)]

theorem eventual_even_relation_free {n : ℕ} (hn : 1<n) {A : Finset ℕ}
    (ne : A.Nonempty) (ev : Even A.card) :
    ∀ᶠ t : ℕ in atTop, Odd t → ¬IsSquare (∏ k ∈ A,actualDisc n t k) := by
  obtain ⟨d,hd⟩ := ev
  let a := commonLeading n^d*(∏ k ∈ A,shiftScale n k)
  have an : a≠0 := by
    dsimp [a,commonLeading,discScalar,shiftScale]
    have nz : (n:ℚ)≠0 := by exact_mod_cast (show n≠0 by omega)
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ nz))
      (pow_ne_zero _ (by norm_num)))) (prod_ne_zero_iff.mpr (fun _ _ => pow_ne_zero _ (pow_ne_zero _ (by norm_num))))
  have dg : (discBank n A).natDegree=2*((n-1)*d) := by
    rw [(bank_shape hn A).1,hd];ring
  have pos : 0<(n-1)*d := Nat.mul_pos (by omega) (by have := Finset.card_pos.mpr ne;omega)
  have lc : (discBank n A).leadingCoeff=a^2 := by rw [(bank_shape hn A).2,hd,pow_add];dsimp [a];ring
  obtain ⟨q,dq,_,dr⟩ := polynomial_part pos an dg lc
  have bound := eventually_avoids_integer_squares (sub_ne_zero.mpr (bank_not_square hn ne q))
    (dr.trans_eq dq.symm)
  have grow : Tendsto (fun t : ℕ => (2:ℕ)^t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [grow.eventually bound] with t cap
  intro odd sq
  obtain ⟨y,hy⟩ := sq
  apply cap y
  rw [Nat.cast_pow,Nat.cast_ofNat,actual_bank hn odd A,hy,Int.cast_mul,pow_two]

theorem even_subbanks {n : ℕ} (hn : 1<n) (A : Finset ℕ) :
    ∀ᶠ t : ℕ in atTop, Odd t → ∀ B ⊆ A, B.Nonempty → Even B.card →
      ¬IsSquare (∏ k ∈ B,actualDisc n t k) := by
  have fin : ∀ᶠ t : ℕ in atTop, ∀ B ∈ A.powerset, Odd t → B.Nonempty → Even B.card →
      ¬IsSquare (∏ k ∈ B,actualDisc n t k) := by
    apply (eventually_all_finset _).mpr
    intro B _
    by_cases ok : B.Nonempty ∧ Even B.card
    · filter_upwards [eventual_even_relation_free hn ok.1 ok.2] with t h using fun odd _ _ => h odd
    · exact Eventually.of_forall (fun _ _ ne ev => (ok ⟨ne,ev⟩).elim)
  filter_upwards [fin] with t h using fun o B sub => h B (mem_powerset.mpr sub) o

#print axioms actual_bank
#print axioms even_subbanks
end
end CunninghamChain.JonesDiscriminantRank
