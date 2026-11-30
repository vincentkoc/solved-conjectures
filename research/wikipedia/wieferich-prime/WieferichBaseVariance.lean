import WieferichLocalMoments

/-! The second-moment bound uses only pairwise coprime prime squares. -/
namespace WieferichPrime.BaseDensity
open Finset

noncomputable def score (S : Finset ℕ) (a : ℕ) := ∑ p ∈ S, signal p a
noncomputable def mass (S : Finset ℕ) := ∑ p ∈ S, weight p
noncomputable def classes (S : Finset ℕ) : ℝ := ∑ p ∈ S, ((lifts p).card : ℝ)

theorem mass_nonneg (S : Finset ℕ) : 0 ≤ mass S := by
  unfold mass weight
  positivity

theorem mass_le_classes (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) : mass S ≤ classes S := by
  apply sum_le_sum
  intro p hp
  unfold weight
  apply div_le_self (by positivity)
  have hpos : 1 ≤ (p:ℝ) := by exact_mod_cast (pr p hp).one_lt.le
  nlinarith

theorem score_lower (A N : ℕ) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) :
    N * mass S - classes S ≤ ∑ a ∈ Ico A (A+N), score S a := by
  classical
  simp only [mass,classes,score,mul_sum,←sum_sub_distrib]
  rw [sum_comm (s:=Ico A (A+N))]
  apply sum_le_sum
  intro p hp
  have h := (abs_le.mp (single_error A N (pr p hp))).1
  linarith

theorem score_square_upper (A N : ℕ) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) :
    (∑ a ∈ Ico A (A+N), (score S a)^2) ≤ N*(mass S)^2+(classes S)^2+N*mass S+classes S := by
  classical
  let w := weight
  let l (p : ℕ) : ℝ := (lifts p).card
  have loc (p : ℕ) (hp : p ∈ S) (q : ℕ) (hq : q ∈ S) :
      (∑ a ∈ Ico A (A+N), signal p a * signal q a) ≤
        N*(w p*w q) + l p*l q + (if p=q then N*w p+l p else 0) := by
    by_cases e : p=q
    · subst q
      simp only [ite_true,←sq,signal_sq (pr p hp)]
      have h := (abs_le.mp (single_error A N (pr p hp))).2
      have w0 : 0 ≤ w p := by dsimp [w,weight]; positivity
      have l0 : 0 ≤ l p := by positivity
      dsimp only [w,l] at *
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg (weight p)),sq_nonneg ((lifts p).card:ℝ)]
    · simp only [if_neg e,add_zero]
      have h := (abs_le.mp (pair_error A N (pr p hp) (pr q hq) e)).2
      dsimp [w,l]
      linarith
  have bound := sum_le_sum (s:=S) (fun p hp => sum_le_sum (s:=S) (fun q hq => loc p hp q hq))
  have swap (f : ℕ → ℕ → ℕ → ℝ) :
      (∑ p ∈ S, ∑ q ∈ S, ∑ a ∈ Ico A (A+N), f p q a) =
        ∑ a ∈ Ico A (A+N), ∑ p ∈ S, ∑ q ∈ S, f p q a := by
    simp_rw [sum_comm (s:=S) (t:=Ico A (A+N))]
  rw [swap] at bound
  simp only [←mul_sum,←sum_mul] at bound
  have diag : ∑ p ∈ S, ∑ q ∈ S, (if p=q then (N:ℝ)*w p+l p else 0) =
      N*(∑ p ∈ S, w p) + ∑ p ∈ S, l p := by
    simp [mul_sum,sum_add_distrib]
  unfold score mass classes
  simp only [sum_add_distrib,←mul_sum,←sum_mul,diag] at bound
  simpa only [w,l,pow_two,add_assoc] using bound

theorem variance_bound (A N : ℕ) (S : Finset ℕ) (pr : ∀ p ∈ S, p.Prime) :
    (∑ a ∈ Ico A (A+N), (score S a-mass S)^2) ≤
      N*mass S + 3*(classes S)^2 + 2*classes S := by
  have ex (a : ℕ) : (score S a-mass S)^2 =
    (score S a)^2 - (2*mass S)*score S a + (mass S)^2 := by ring
  simp_rw [ex]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,Nat.card_Ico]
  simp only [Nat.add_sub_cancel_left,nsmul_eq_mul]
  have m := mass_nonneg S
  have l : 0 ≤ classes S := m.trans (mass_le_classes S pr)
  nlinarith only [score_square_upper A N S pr,
    mul_le_mul_of_nonneg_left (score_lower A N S pr) (show 0 ≤ 2*mass S by positivity),
    mul_le_mul_of_nonneg_right (mass_le_classes S pr) l,l]

#print axioms WieferichPrime.BaseDensity.score_lower
#print axioms WieferichPrime.BaseDensity.score_square_upper
#print axioms WieferichPrime.BaseDensity.variance_bound
end WieferichPrime.BaseDensity
