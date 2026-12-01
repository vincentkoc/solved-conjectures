import LychrelLogHorizon

/-! Exact decimal-length frequencies and the original Lychrel stopping predicate. -/
namespace LychrelNumbers.NineRuns
open Filter Real
open scoped Topology

theorem original_type : (type_of% @LychrelNumbers.no_lychrel_numbers_base10) ↔
    ∀ n : ℕ, 0<n → ∃ T, Early T n := by
  change (∀ n : ℕ, 0<n → ¬ (∀ k : ℕ, ¬ IsPalindrome10 (lychrelStep^[k] n))) ↔ _
  constructor
  · intro h n hp
    obtain ⟨k,hk⟩ := Classical.not_forall_not.mp (h n hp)
    exact ⟨k,k,le_rfl,hk⟩
  · rintro h n hp avoid
    obtain ⟨_,k,_,hk⟩ := h n hp
    exact avoid k hk

theorem mem_early {T d n : ℕ} : n∈earlyStarts T d ↔ width n=d ∧
    ∃ t≤T, IsPalindrome10 (lychrelStep^[t] n) := by
  classical
  change _ ∈ (Finset.range (10^d)).filter _ ↔ _
  rw [Finset.mem_filter,Finset.mem_range]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  rw [← h.1]
  exact Nat.lt_base_pow_length_digits (by decide : 1<10)

theorem width_mass_zero {c : ℝ} (hc : 0<c) (limit : c<1/(2*log 10)) :
    Tendsto (fun d : ℕ => ((earlyStarts (horizon c d) d).card:ℝ)/(10:ℝ)^d) atTop (𝓝 0) := by
  have logpos := log_pos (by norm_num : (1:ℝ)<10)
  have hgap := (lt_div_iff₀ (by positivity : (0:ℝ)<2*log 10)).mp limit
  let g := (1-2*c*log 10)/2
  have pos : 0<g := by dsimp [g]; linarith
  have bound := stretched_exception hc pos (by dsimp [g]; linarith)
  have up := (tendsto_rpow_atTop pos).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop)
  have down := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp up)
  exact squeeze_zero' (Eventually.of_forall fun _ => by positivity) bound down

/-- The denominator is the number of positive (d+1)-digit integers. -/
theorem decimal_fraction {c : ℝ} (hc : 0<c) (limit : c<1/(2*log 10)) :
    Tendsto (fun d : ℕ => ((earlyStarts (horizon c (d+1)) (d+1)).card:ℝ)/(9*10^d)) atTop (𝓝 0) := by
  have h := (width_mass_zero hc limit).comp (tendsto_add_atTop_nat 1)
  have frac := h.const_mul (10/9:ℝ)
  convert frac using 1
  · ext d
    change _ = 10/9*(_/10^(d+1))
    rw [pow_succ]; ring
  · norm_num

#print axioms LychrelNumbers.NineRuns.original_type
#print axioms LychrelNumbers.NineRuns.mem_early
#print axioms LychrelNumbers.NineRuns.decimal_fraction
end LychrelNumbers.NineRuns
