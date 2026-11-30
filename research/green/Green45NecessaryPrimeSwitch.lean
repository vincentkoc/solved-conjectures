import Green45MovedAuxiliaryMenu
import FormalConjectures.GreensOpenProblems.«45»

/-! # A switched prime outside every fixed menu in a Green 45 cover -/

namespace Green45NecessaryPrimeSwitch

open Finset Filter Real Green45MovedResidueDebt Green45MovedAuxiliaryMenu
open scoped Topology

/-- The exact type of the pinned tenfold covering question. -/
def greenClaim : Prop := ∀ᶠ N : ℕ in atTop, ∃ a : ℕ → ℕ, Covers 10 N a

/-- A successful cover must change a prime above each fixed auxiliary menu
and below the stated moving cutoff. Applies to every witness. -/
theorem prime_switch (P : ℕ) : ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop, ∀ a : ℕ → ℕ,
    Covers 10 N a → ∃ p ∈ N.primesLE, P < p ∧ ¬ a p ≡ 0 [MOD p] ∧
      (p:ℝ) ≤ 1 + N / exp (b*log (log N)^8) := by
  obtain ⟨b,bp,allN⟩ := fixed_menu (r:=8) (by decide) P
  have tend := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine ⟨b,bp,?_⟩
  filter_upwards [allN,tend.eventually_gt_atTop 0,eventually_ge_atTop 2] with N bound large np a cover
  change 0 < log (log N) at large
  have positive : 0 < b*log (log N)^8 := by positivity
  let S := N.primesLE.filter fun p => P < p ∧ ¬ a p ≡ 0 [MOD p]
  have ne : S.Nonempty := by
    by_contra empty
    have impossible := bound a N (by omega) le_rfl cover (by
      intro p hp hi _
      by_contra miss
      exact empty ⟨p,mem_filter.mpr ⟨hp,hi,miss⟩⟩)
    simp [div_self (by exact_mod_cast (show N ≠ 0 by omega) : (N:ℝ) ≠ 0)] at impossible
    linarith
  let p := S.min' ne
  obtain ⟨mem,high,moved⟩ := mem_filter.mp (S.min'_mem ne)
  have pr := (Nat.mem_primesLE.mp mem).2
  have pm : 0 < p-1 := by have := pr.two_le; change 0 < S.min' ne-1; omega
  have fit : p-1 ≤ N := (Nat.sub_le ..).trans (Nat.mem_primesLE.mp mem).1
  have estimate := bound a (p-1) pm fit cover (by
    intro q hq hP hqsmall
    by_contra miss
    have sq : q ∈ S := mem_filter.mpr ⟨hq,hP,miss⟩
    have lower : p ≤ q := S.min'_le _ sq
    omega)
  have yr : (0:ℝ) < (p-1:ℕ) := by exact_mod_cast pm
  have nr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have le := Real.exp_le_exp.mpr estimate
  rw [exp_log (div_pos nr yr)] at le
  have payment := (le_div_iff₀ yr).mp le
  have applied : ((p-1:ℕ):ℝ) ≤ N / exp (b*log (log N)^8) :=
    (le_div_iff₀ (exp_pos _)).mpr (by linarith)
  have eq : (p:ℝ) = ((p-1:ℕ):ℝ)+1 := by exact_mod_cast (show p = p-1+1 by omega)
  exact ⟨p,mem,high,moved,by linarith⟩

/-- Requiring the prime switch for every fixed P gives an equivalent
strengthening of the literal existential Green 45 claim. -/
theorem canonical_iff : greenClaim ↔ ∀ P : ℕ, ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop,
    ∃ a : ℕ → ℕ, Covers 10 N a ∧ ∃ p ∈ N.primesLE, P < p ∧ ¬ a p ≡ 0 [MOD p] ∧
      (p:ℝ) ≤ 1 + N / exp (b*log (log N)^8) := by
  constructor
  · intro h P
    obtain ⟨b,bp,ev⟩ := prime_switch P
    refine ⟨b,bp,?_⟩
    filter_upwards [h,ev] with N ha all
    obtain ⟨a,cover⟩ := ha
    exact ⟨a,cover,all a cover⟩
  · intro h
    obtain ⟨_,_,ev⟩ := h 0
    filter_upwards [ev] with N ha
    obtain ⟨a,cover,_⟩ := ha
    exact ⟨a,cover⟩

end Green45NecessaryPrimeSwitch

#print axioms Green45NecessaryPrimeSwitch.greenClaim
#print axioms Green45NecessaryPrimeSwitch.prime_switch
#print axioms Green45NecessaryPrimeSwitch.canonical_iff
