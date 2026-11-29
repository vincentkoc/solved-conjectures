import HosoyaRoughPrimeWindows

/-! A lower count for rough upper Hosoya values in every translated interval. -/
namespace Arxiv.«2211.10788».RoughReturns
open Filter Finset Real

private theorem count_multiples {a X M : ℕ} (mp : 0<M) {P : ℕ → Prop} [DecidablePred P]
    (all : ∀ n, 0<n → M∣n → P n) : X/M ≤ ((Ioc a (a+X)).filter P).card := by
  let f (i : ℕ) := a/M*M+i*M
  have start := Nat.div_mul_le_self a M
  have first : a<a/M*M+M := by
    have := Nat.div_add_mod' a M
    have := Nat.mod_lt a mp
    omega
  have target (i : ℕ) (hi : i∈Icc 1 (X/M)) : f i ∈ (Ioc a (a+X)).filter P := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hi
    have begin' := Nat.mul_le_mul_right M lo
    have end' := (Nat.mul_le_mul_right M hi).trans (Nat.div_mul_le_self X M)
    have e : a<f i ∧ f i≤a+X := by dsimp [f];simp only [one_mul] at begin';omega
    exact mem_filter.mpr ⟨mem_Ioc.mpr e,all _ (by omega) (by dsimp [f];rw [←add_mul];exact dvd_mul_left ..)⟩
  have inj : Function.Injective f := by
    intro i j eq
    exact Nat.eq_of_mul_eq_mul_right mp (Nat.add_left_cancel eq)
  have sub : (Icc 1 (X/M)).image f ⊆ (Ioc a (a+X)).filter P := by
    intro n hn;obtain ⟨i,hi,rfl⟩ := mem_image.mp hn;exact target i hi
  simpa only [card_image_of_injective _ inj,Nat.card_Icc,Nat.add_one_sub_one] using card_le_card sub

/-- The implied constant is uniform in translations. The prime factors are those of the
entire canonical upper value at the indicated index. -/
theorem rough_count_every_interval {ε : ℝ} (ep : 0<ε) (ele : ε≤1) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ X : ℕ in atTop, ∀ a : ℕ,
      ⌊(X:ℝ)^(1-ε)⌋₊ ≤ ((Ioc a (a+X)).filter
        (fun n => c*roughScale X < ((lucasFibonacciSum n).minFac:ℝ))).card := by
  obtain ⟨c,hc,good⟩ := rough_multiples_in_windows ep ele
  refine ⟨c,hc,?_⟩
  filter_upwards [good,eventually_ge_atTop (1:ℕ)] with X ⟨M,mp,le,all⟩ xh a
  have xp : 0<(X:ℝ) := by exact_mod_cast xh
  have mr : 0<(M:ℝ) := by exact_mod_cast mp
  have count : ⌊(X:ℝ)^(1-ε)⌋₊ ≤ X/M := by
    rw [Real.rpow_sub xp,Real.rpow_one]
    have e := div_le_div_of_nonneg_left xp.le mr le
    simpa only [Nat.floor_div_natCast,Nat.floor_natCast] using Nat.floor_le_floor e
  apply count.trans (count_multiples mp ?_)
  intro n hn dv
  have U : lucasFibonacciSum n ≠ 1 := by
    have fib := Nat.fib_pos.mpr hn
    unfold lucasFibonacciSum
    omega
  exact all n dv _ (Nat.minFac_prime U) (Nat.minFac_dvd _)

#print axioms rough_count_every_interval
end Arxiv.«2211.10788».RoughReturns
