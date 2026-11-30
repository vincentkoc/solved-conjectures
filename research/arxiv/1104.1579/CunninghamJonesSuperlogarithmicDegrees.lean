import CunninghamJonesSuperlogarithmicWindow

/-! Count reducible pairs up to each parameter's own log-log enlarged degree cutoff. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Classical

def superlogDegree (n t : ℕ) :=
  Nat.log 2 t*(Nat.log 2 (Nat.log 2 t+2)+1)/(4096*n)

theorem superlog_mono (n : ℕ) : Monotone (superlogDegree n) := by
  intro a b ab
  unfold superlogDegree
  apply Nat.div_le_div_right
  gcongr

noncomputable def superlogFailures (n T : ℕ) :=
  (failures (superlogDegree n T) T).filter (fun v => v.1≤ superlogDegree n v.2)

theorem mem_superlogFailures {j t n T : ℕ} : (j,t)∈superlogFailures n T ↔
    0<j ∧ j≤ superlogDegree n t ∧ t≤T ∧ bad t j := by
  simp only [superlogFailures,mem_filter,mem_failures]
  constructor
  · tauto
  · rintro ⟨jp,degree,height,hit⟩
    exact ⟨⟨⟨jp,degree.trans (superlog_mono n height)⟩,height,hit⟩,degree⟩

theorem moving_superlogarithmic_window {n : ℕ} (hn : 0<n) :
    ∀ᶠ T : ℕ in atTop, (superlogFailures n T).card^n≤T := by
  filter_upwards [superlogarithmic_window hn] with T lim
  have sub : superlogFailures n T ⊆ failures (superlogDegree n T) T := filter_subset ..
  apply (Nat.pow_le_pow_left (card_le_card sub) n).trans
  apply lim
  rw [Nat.mul_comm (4096*n)]
  exact Nat.div_mul_le_self _ _

theorem all_fixed_log_multiples {n : ℕ} (hn : 0<n) (A : ℕ) :
    ∀ᶠ T : ℕ in atTop, (failures (A*Nat.log 2 T) T).card^n≤T := by
  have grows : Tendsto (fun T : ℕ => Nat.log 2 T+2) atTop atTop :=
    tendsto_atTop_mono (fun T => Nat.le_add_right _ 2) log_two_tendsto
  filter_upwards [grows.eventually (log_two_tendsto.eventually_ge_atTop (4096*n*A)),
    superlogarithmic_window hn] with T big bound
  apply bound
  have paid := Nat.mul_le_mul_left (Nat.log 2 T) big
  nlinarith only [paid]

#print axioms mem_superlogFailures
#print axioms moving_superlogarithmic_window
#print axioms all_fixed_log_multiples
end CunninghamChain.JonesFactorCounting
