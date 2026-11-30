import WieferichNormalOrder

/-! Upper uniform density of bases with at most a fixed number of Wieferich primes. -/
namespace WieferichPrime.BaseDensity
open Finset Real Filter
open scoped Topology

/-- Every finite set of distinct witnesses has size at most K. -/
def scarce (K a : ℕ) : Prop :=
  ∀ T : Finset ℕ, (∀ p ∈ T, IsWieferichPrimeBase a p) → T.card ≤ K

noncomputable def scarceIn (A N K : ℕ) : Finset ℕ := by
  classical
  exact (Ico (A+1) (A+1+N)).filter (scarce K)

theorem scarce_uniform (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ A : ℕ, ((scarceIn A N K).card:ℝ) / N ≤ δ := by
  have ll : Tendsto (fun N : ℕ => log (log (N:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 16, ll.eventually_ge_atTop (errorConstant+5),
    ll.eventually_ge_atTop (4*errorConstant),ll.eventually_ge_atTop (2*(K:ℝ)+1),
    ll.eventually_ge_atTop (32/δ)] with N hn hs hscale hk hdelta A
  let L := log (log (N:ℝ))
  change 2*(K:ℝ)+1 ≤ L at hk
  have pos : 0<L := by linarith [Nat.cast_nonneg (α:=ℝ) K]
  have sub : scarceIn A N K ⊆ exceptions A N (1/2) := by
    classical
    intro a ha
    have ⟨mem,small⟩ := mem_filter.mp ha
    apply mem_filter.mpr ⟨mem,?_⟩
    let T := (cut N).primesLE.filter (IsWieferichPrimeBase a)
    have le : (T.card:ℝ) ≤ K := by exact_mod_cast small T (fun _ hp => (mem_filter.mp hp).2)
    change (1:ℝ)/2 ≤ |(T.card:ℝ)/L-1|
    have frac : (T.card:ℝ)/L ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith)
    linarith [neg_le_abs ((T.card:ℝ)/L-1)]
  have b := exception_bound A hn (show (0:ℝ)<1/2 by norm_num) hs (by linarith)
  have d : (32:ℝ)/L ≤ δ := (div_le_iff₀ pos).mpr (by
    simpa [mul_comm] using (div_le_iff₀ hδ).mp hdelta)
  have cmp : ((scarceIn A N K).card:ℝ) ≤ (exceptions A N (1/2)).card := by
    exact_mod_cast card_le_card sub
  exact (div_le_div_of_nonneg_right cmp (Nat.cast_nonneg N)).trans (b.trans (by norm_num;exact d))

theorem pointwise_iff :
    (type_of% WieferichPrime.infinite_isWieferichPrimeBase) ↔ ∀ a K, ¬ scarce K a := by
  classical
  constructor
  · intro h a K bound
    obtain ⟨T,sub,eq⟩ := (h a).exists_subset_card_eq (K+1)
    have le := bound T (fun p hp => sub hp)
    omega
  · intro h a fin
    apply h a fin.toFinset.card
    intro T sub
    exact Finset.card_le_card (show T ⊆ fin.toFinset from fun p hp => fin.mem_toFinset.mpr (sub p hp))

#print axioms WieferichPrime.BaseDensity.pointwise_iff
#print axioms WieferichPrime.BaseDensity.scarce_uniform
end WieferichPrime.BaseDensity
