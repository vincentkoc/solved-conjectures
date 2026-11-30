import Green39BinomialAvoidance
import Green39PrimeAffineThreshold

/-! # Failure probability of covering a fixed net on a uniform finite-group slice -/

open Finset Real Green39BinomialAvoidance Green39TypicalDifferenceSet Green39CatalogueTails
open Green39IndependentSliceProbability Green39SliceExtensions
open scoped Classical Pointwise

namespace Green39NetCoverProbability

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem miss (x : G) (B : Finset G) {a : ℕ} (fit : a≤Fintype.card G) :
    chance (fun A => x ∉ A+B) a ≤ exp (-((B.card:ℝ)*a)/Fintype.card G) := by
  classical
  let D := B.image fun b => x-b
  have dc : D.card=B.card := card_image_of_injective _ (fun _ _ h => sub_right_inj.mp h)
  have sub : good (fun A => x∉A+B) a ⊆ Dᶜ.powersetCard a := by
    intro A ha
    obtain ⟨ac,no⟩ := mem_good.mp ha
    apply mem_powersetCard.mpr ⟨?_,ac⟩
    intro u hu
    apply mem_compl.mpr
    rintro ind
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ind
    exact no (mem_add.mpr ⟨x-b,hu,b,hb,sub_add_cancel ..⟩)
  let N := Fintype.card G
  have bn : B.card≤N := B.card_le_univ
  have count : (good (fun A => x∉A+B) a).card ≤ (N-B.card).choose a :=
    (card_le_card sub).trans (by simp [card_powersetCard,card_compl,dc,N])
  calc
    _ ≤ ((N-B.card).choose a:ℝ)/(N.choose a:ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ ≤ _ := by
      have h := avoid_exp (p:=N) (m:=N-B.card) Fintype.card_pos fit (Nat.sub_le N _)
      simpa only [Nat.cast_sub bn,sub_sub_cancel,neg_mul] using h

theorem net_failure (B U R : Finset G) (net : univ ⊆ R+(U-U)) {a : ℕ} (fit : a≤Fintype.card G) :
    chance (fun A => A+(B+(U-U)) ≠ univ) a ≤ R.card*exp (-((B.card:ℝ)*a)/Fintype.card G) := by
  classical
  have mono := chance_mono a (P:=fun A => A+(B+(U-U))≠univ) (Q:=fun A => ∃ r ∈ R, r∉A+B) (by
    intro A bad
    by_contra! all
    have sub : R⊆A+B := all
    apply bad
    apply eq_univ_of_forall
    intro x
    have hx := net (mem_univ x)
    rw [←add_assoc]
    exact add_subset_add_right sub hx)
  let q := exp (-((B.card:ℝ)*a)/Fintype.card G)
  calc
    _ ≤ ∑ r ∈ R, chance (fun A => r∉A+B) a := mono.trans (chance_catalogue R _ _)
    _ ≤ ∑ _r ∈ R, q := sum_le_sum fun r _ => miss r B fit
    _ = _ := by simp [q]

#print axioms miss
#print axioms net_failure

end Green39NetCoverProbability
