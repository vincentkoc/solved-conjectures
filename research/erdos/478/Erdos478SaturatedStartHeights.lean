import Erdos478PowerStartHeights
import Erdos478SaturatedMomentPrimes

/-! # Many completely split primes have no small rational collision lifts -/
namespace Erdos478.RationalStarts
open Filter Real Finset PrimeSpacing PowerIntervals
open scoped Classical
noncomputable section

private theorem witness_mem {W : ℕ → Prop} {r : ℝ} {p X : ℕ} :
    p∈witnesses W r X ↔ p∈Nat.primesLE X ∧ (X:ℝ)^r<p ∧ W p := by
  simp only [witnesses,mem_filter]

/-- Remove the height exceptions on each power interval. The exponents governing
the number of witnesses and the forbidden heights are independent. -/
theorem retain_large_lifts (W : ℕ → Prop)
    (many : ∀ r : ℝ, 0<r → r<1 → ∀ᶠ X : ℕ in atTop, (X:ℝ)^r≤(witnesses W r X).card)
    {e α : ℝ} (he : 0≤e) (ee : e<1) (ha : 0<α) (aa : α<1) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^α≤(witnesses (fun p => W p ∧ ¬SmallLift p (powerCut e p)) α X).card := by
  let r := (max e α+1)/2
  have hi : max e α<r := by dsimp [r];have := max_lt ee aa;linarith
  have er := (le_max_left e α).trans_lt hi
  have ar := (le_max_right e α).trans_lt hi
  have r1 : r<1 := by dsimp [r];have := max_lt ee aa;linarith
  have grow := (tendsto_rpow_atTop (sub_pos.mpr ar)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,many r (ha.trans ar) r1,power_sparse he ee.le er,
    grow.eventually_ge_atTop 2] with X hx old few room
  let G := witnesses (fun p => W p ∧ ¬SmallLift p (powerCut e p)) α X
  let E := badPrimes (powerCut e) X
  have x1 : (1:ℝ)≤X := by exact_mod_cast (by omega : 1≤X)
  have pos := zero_lt_one.trans_le x1
  have cover : witnesses W r X⊆G∪E := by
    intro p h
    obtain ⟨mem,above,ok⟩ := witness_mem.mp h
    by_cases small : SmallLift p (powerCut e p)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,small⟩)
    · exact mem_union_left _ (witness_mem.mpr ⟨mem,(rpow_le_rpow_of_exponent_le x1 ar.le).trans_lt above,ok,small⟩)
  have counts : ((witnesses W r X).card:ℝ)≤G.card+E.card := by
    exact_mod_cast (card_le_card cover).trans (card_union_le ..)
  have wide : 2*(X:ℝ)^α≤(X:ℝ)^r := by
    rw [show r=(r-α)+α by ring,rpow_add pos]
    exact mul_le_mul_of_nonneg_right room (rpow_nonneg pos.le _)
  change (E.card:ℝ)≤(X:ℝ)^r/2 at few
  change (X:ℝ)^α≤(G.card:ℝ)
  linarith only [old,few,counts,wide]

def HeightStage (L m : ℕ) (s b e : ℝ) (p : ℕ) : Prop :=
  ((SaturatedGaps L m p ∧ ¬Cluster p (L+1) ⌊(p:ℝ)^s⌋₊) ∧ PowerMoment b p) ∧ ¬SmallLift p (powerCut e p)

theorem stage_many (L m : ℕ) (hm : 0<m) {s b e α : ℝ}
    (hs : 0<s) (ss : s<1) (hb : 0≤b) (bb : b<1) (he : 0≤e) (ee : e<1) (ha : 0<α) (aa : α<1) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^α≤(witnesses (HeightStage L m s b e) α X).card :=
  retain_large_lifts _ (fun _ => saturated_moment_primes L m hm hs ss hb bb) he ee ha aa

#print axioms retain_large_lifts
#print axioms HeightStage
#print axioms stage_many
end
end Erdos478.RationalStarts
