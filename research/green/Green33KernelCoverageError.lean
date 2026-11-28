import Green33KernelSlideMean
open Finset Green33SlideFloor Green33LayerSlides
open scoped BigOperators Pointwise
namespace Green33KernelLaw

/-- Changing the number of independent trials changes a miss probability
by at most the number changed times the single-trial hit probability. -/
theorem trial_error (x : ℝ) (xp : 0 ≤ x) (xc : x ≤ 1) (a b : ℕ) :
    |x^a - x^b| ≤ |(a : ℝ) - b| * (1-x) := by
  have up (b d : ℕ) : x^b - x^(b+d) ≤ d*(1-x) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h := mul_le_mul_of_nonneg_right (pow_le_one₀ xp xc (n:=b+d)) (sub_nonneg.mpr xc)
      rw [Nat.add_succ,pow_succ,Nat.cast_succ]
      linarith
  have le (b d : ℕ) : |x^(b+d)-x^b| ≤ |((b+d : ℕ) : ℝ)-b| *(1-x) := by
    have h := pow_le_one₀ xp xc (n:=d)
    have p := mul_le_mul_of_nonneg_left h (pow_nonneg xp b)
    rw [abs_of_nonpos (by rw [pow_add]; linarith),Nat.cast_add]
    have eq : (b : ℝ)+d-b=d := by ring
    rw [eq,abs_of_nonneg (Nat.cast_nonneg d),neg_sub]
    exact up b d
  rcases le_total b a with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact le b d
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [abs_sub_comm (x^a),abs_sub_comm (a : ℝ)]
    exact le a d

/-- Row slots close to kernel order in L¹ whenever total slot excess
and the number of missed original targets are small. -/
theorem row_error {C : Type*} [Fintype C] (q u : C → ℝ) (K : ℝ)
    (capacity : ∀ c, u c ≤ q c) (bounded : ∀ c, u c ≤ K) :
    ∑ c, |q c-K| ≤ (∑ c,q c) - Fintype.card C*K + 2*(Fintype.card C*K-∑ c,u c) := by
  calc
    _ ≤ ∑ c, (q c-K+2*(K-u c)) := sum_le_sum fun c _ => abs_le.mpr ⟨by linarith [capacity c],by linarith [bounded c]⟩
    _ = _ := by simp [sum_add_distrib,sum_sub_distrib,← mul_sum]
#print axioms trial_error
#print axioms row_error


variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}

omit [DecidableEq H] in
theorem order_product (π : H →+ ZMod m) (onto : Function.Surjective π) :
    Fintype.card H = m.val*Fintype.card π.ker := by
  let e := sectionCoordinates π (Function.surjInv onto) (Function.rightInverse_surjInv onto)
  simpa only [Fintype.card_prod,ZMod.card] using (Fintype.card_congr e).symm

omit [DecidableEq H] in
theorem fiber_capacity (π : H →+ ZMod m) (onto : Function.Surjective π) (S : Finset H) (c : ZMod m) :
    (layer π S c).card ≤ Fintype.card π.ker := by
  let e := sectionCoordinates π (Function.surjInv onto) (Function.rightInverse_surjInv onto)
  rw [← card_univ]
  apply card_le_card_of_injOn (fun a => (e.symm a).2) (fun _ _ => mem_univ _)
  intro a ha b hb eq
  apply e.symm.injective
  apply Prod.ext _ eq
  change π a = π b
  exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm

theorem row_slot_error (π : H →+ ZMod m) (onto : Function.Surjective π) (B : Finset H) (one : Set.InjOn π B) :
    ∑ c : ZMod m, |((singlesRow π B c).card : ℝ)-Fintype.card π.ker| ≤
      B.card.choose 2 - (Fintype.card H : ℝ) + 2*(Fintype.card H - ((crossSet π B).card : ℝ)) := by
  let X := crossSet π B
  let q (c : ZMod m) : ℝ := (singlesRow π B c).card
  let u (c : ZMod m) : ℝ := (layer π X c).card
  have total := singles_slot_total π B one
  have slots : ∑ c, q c = B.card.choose 2 := by
    rw [Nat.cast_choose_two]
    dsimp only [q]
    linarith
  have sumN : ∑ c : ZMod m, (layer π X c).card = X.card := by
    simpa [layer] using sum_card_fiberwise_eq_card_filter X (univ : Finset (ZMod m)) π
  have rows : ∑ c, u c = X.card := by dsimp only [u]; exact_mod_cast sumN
  have mass : (Fintype.card (ZMod m) : ℝ) * Fintype.card π.ker = Fintype.card H := by
    rw [ZMod.card];exact_mod_cast (order_product π onto).symm
  have h := row_error q u (Fintype.card π.ker) (fun c => by dsimp only [u,q,X]; exact_mod_cast singles_row_capacity π B one c)
    (fun c => by dsimp only [u]; exact_mod_cast fiber_capacity π onto X c)
  rwa [slots,rows,mass] at h
#print axioms row_slot_error

theorem binomial_miss_error (π : H →+ ZMod m) (onto : Function.Surjective π) (B : Finset H)
    (one : Set.InjOn π B) :
    let K := Fintype.card π.ker
    |mixedMean π B - (1-(1-1/(K : ℝ))^K)| ≤
      (B.card.choose 2 - (Fintype.card H : ℝ) + 2*(Fintype.card H - ((crossSet π B).card : ℝ))) / Fintype.card H := by
  let K := Fintype.card π.ker
  let x : ℝ := 1-1/(K : ℝ)
  let q (c : ZMod m) := (singlesRow π B c).card
  have kp : (0 : ℝ) < K := by dsimp [K]; positivity
  have k1 : (1 : ℝ) ≤ K := by exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty π.ker)
  have xp : 0 ≤ x := sub_nonneg.mpr ((div_le_one kp).mpr k1)
  have xc : x ≤ 1 := sub_le_self _ (by positivity)
  have norm : |mixedMean π B-(1-x^K)| = |𝔼 c : ZMod m, (x^(q c) - x^K)| := by
    rw [mixed_row_mean π onto B one,expect_sub_distrib,Fintype.expect_const]
    change |(1-_)-(1-x^K)|=|_-x^K|
    rw [show ∀ a b : ℝ, (1-a)-(1-b) = b-a by intros; ring,abs_sub_comm]
  have individual (c : ZMod m) : |x^q c - x^K| ≤ |(q c : ℝ)-K|/K := by
    have h := trial_error x xp xc (q c) K
    rwa [show 1-x=1/(K : ℝ) by dsimp [x];ring, mul_one_div] at h
  have N : ((m.val : ℝ)*(K : ℝ)) = Fintype.card H := by exact_mod_cast (order_product π onto).symm
  change |mixedMean π B-(1-x^K)| ≤ _
  rw [norm]
  calc
    _ ≤ 𝔼 c : ZMod m, |x^q c - x^K| := abs_expect_le _ _
    _ ≤ 𝔼 c : ZMod m, |(q c : ℝ)-K|/K := expect_le_expect fun c _ => individual c
    _ = (∑ c : ZMod m, |(q c : ℝ)-K|)/Fintype.card H := by
      rw [expect_eq_sum_div_card,← sum_div,card_univ,ZMod.card,div_div,mul_comm (K : ℝ),N]
    _ ≤ _ := div_le_div_of_nonneg_right (row_slot_error π onto B one) (Nat.cast_nonneg _)
#print axioms binomial_miss_error

/-- The physical mean differs from the binomial coverage coefficient by
the unordered-pair excess, missing targets and the cost of omitted pairs. -/
theorem full_mean_error (π : H →+ ZMod m) (onto : Function.Surjective π) (T B : Finset H)
    (sub : B ⊆ T) (one : Set.InjOn π B) :
    let K := Fintype.card π.ker
    |meanCoverage π T - (1-(1-1/(K : ℝ))^K)| ≤
      (((T.card+1).choose 2 : ℕ) : ℝ) / Fintype.card H - 1 +
        2*(1-((T+T).card : ℝ)/Fintype.card H) + 2*(omittedPairs T B/Fintype.card H) := by
  let N : ℝ := Fintype.card H
  let K := Fintype.card π.ker
  let p : ℝ := 1-(1-1/(K : ℝ))^K
  let μ := mixedMean π B
  let L := omittedPairs T B
  have np : 0 < N := by dsimp [N]; positivity
  obtain ⟨low,up⟩ := mean_comparison π T B sub one
  have row := binomial_miss_error π onto B one
  change |μ-p| ≤ _/N at row
  have rm := (le_div_iff₀ np).mp row
  have h := missing_pair_budget π T B sub one
  have hc : ((T+T).card : ℝ) + (B.card.choose 2 : ℝ) ≤ (crossSet π B).card + ((T.card+1).choose 2 : ℝ) := by exact_mod_cast h
  have omitted : L = (((T.card+1).choose 2 : ℕ) : ℝ) - B.card.choose 2 := rfl
  have dev : |meanCoverage π T - p| ≤ L/N + |μ-p| := by
    rw [show meanCoverage π T-p=(meanCoverage π T-μ)+(μ-p) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr low)]
    change meanCoverage π T ≤ μ+L/N at up
    linarith
  change |meanCoverage π T - p| ≤ _/N-1+2*(1-_/N)+2*(L/N)
  apply dev.trans
  field_simp [np.ne']
  change |μ-p| *N ≤ _ at rm
  dsimp only [N] at *
  linarith
#print axioms full_mean_error

end Green33KernelLaw
