import CunninghamJonesEvenDiscriminantRelations

/-! Negative leading sign rules out odd relations as well, at every sufficiently late odd exponent. -/
namespace CunninghamChain.JonesDiscriminantRank
open Polynomial Finset Filter
open scoped Classical
noncomputable section

theorem negative_odd_bank {n : ℕ} (hn : 1<n) (sign : Odd (n*(n-1)/2)) {A : Finset ℕ}
    (ne : A.Nonempty) (odd : Odd A.card) :
    ∀ᶠ t : ℕ in atTop, Odd t → ¬IsSquare (∏ k ∈ A,actualDisc n t k) := by
  have npos : (0:ℚ)<n := by exact_mod_cast (show 0<n by omega)
  have cp : commonLeading n<0 := by
    unfold commonLeading discScalar
    rw [sign.neg_one_pow,neg_one_mul,neg_mul]
    exact neg_neg_of_pos (mul_pos (pow_pos npos _) (pow_pos (by norm_num) _))
  have scales : 0<(∏ k ∈ A,shiftScale n k) := prod_pos (fun k _ => by dsimp [shiftScale];positivity)
  have lead : (discBank n A).leadingCoeff<0 := by
    rw [(bank_shape hn A).2]
    exact mul_neg_of_neg_of_pos (odd.pow_neg cp) (pow_pos scales _)
  have deg : 0<(discBank n A).degree := natDegree_pos_iff_degree_pos.mp (by
    rw [(bank_shape hn A).1];exact Nat.mul_pos (by omega) (card_pos.mpr ne))
  have lim := (discBank n A).tendsto_atBot_of_leadingCoeff_nonpos deg lead.le
  have grow : Tendsto (fun t : ℕ => (2:ℚ)^t) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [(lim.comp grow).eventually_lt_atBot 0] with t h
  intro od
  apply not_isSquare_of_neg
  have z : (discBank n A).eval ((2:ℚ)^t)<0 := h
  rw [actual_bank hn od A] at z
  exact_mod_cast z

theorem full_at_negative_sign {n : ℕ} (hn : 1<n) (sign : Odd (n*(n-1)/2)) (A : Finset ℕ) :
    ∀ᶠ t : ℕ in atTop, Odd t → ∀ B ⊆ A, B.Nonempty → ¬IsSquare (∏ k ∈ B,actualDisc n t k) := by
  have fin : ∀ᶠ t : ℕ in atTop, ∀ B ∈ A.powerset, Odd t → B.Nonempty →
      ¬IsSquare (∏ k ∈ B,actualDisc n t k) := by
    apply (eventually_all_finset _).mpr
    intro B _
    by_cases ne : B.Nonempty
    · obtain e|o := Nat.even_or_odd B.card
      · filter_upwards [eventual_even_relation_free hn ne e] with t h using fun odd _ => h odd
      · filter_upwards [negative_odd_bank hn sign ne o] with t h using fun odd _ => h odd
    · exact Eventually.of_forall (fun _ _ h => (ne h).elim)
  filter_upwards [fin] with t h using fun o B sub => h B (mem_powerset.mpr sub) o

theorem negative_sign_iff (n : ℕ) : Odd (n*(n-1)/2) ↔ n%4=2 ∨ n%4=3 := by
  obtain ⟨j,rfl⟩|⟨j,rfl⟩ := Nat.even_or_odd n
  · by_cases zero : j=0
    · subst j;decide
    have eq : (j+j)*(j+j-1)/2=j*(2*j-1) := by
      rw [show j+j=2*j by omega,Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    rw [eq,Nat.odd_mul,Nat.odd_iff,Nat.odd_iff]
    omega
  · have eq : (2*j+1)*(2*j+1-1)/2=(2*j+1)*j := by
      rw [show 2*j+1-1=2*j by omega,show (2*j+1)*(2*j) = ((2*j+1)*j)*2 by ring,Nat.mul_div_cancel _ (by decide : 0<2)]
    rw [eq,Nat.odd_mul,Nat.odd_iff,Nat.odd_iff]
    omega

#print axioms full_at_negative_sign
#print axioms negative_sign_iff
end
end CunninghamChain.JonesDiscriminantRank
