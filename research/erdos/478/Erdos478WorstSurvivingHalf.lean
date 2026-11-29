import Erdos478SeparatedHalfMass
import Erdos478FixedGapErasureScale

/-! Minimum remaining factorial deficit over both open halves and all admissible erasures. -/
namespace Erdos478.HalfDeficitDensity
open Finset Filter PrimeSpacing RobustHalves SplittingDensity EffectiveResolvent
noncomputable section

def allowed (c : ℝ) (b p : ℕ) (J : Finset ℕ) (W : Finset (Finset ℕ)) : Prop :=
  J ∈ ({Ico 1 (p/2), Ioo (p/2) p} : Finset (Finset ℕ)) ∧ W.card ≤ b ∧
    ∀ w ∈ W, ∀ x ∈ w, ∀ y ∈ w, x ≤ y + logCut c p

def indexDeficit (p : ℕ) (S : Finset ℕ) := S.card - (S.image (fun i => i.factorial % p)).card

def worstDeficit (c : ℝ) (b p : ℕ) : ℕ := sInf
  {d : ℕ | ∃ J W, allowed c b p J W ∧ indexDeficit p (J \ W.biUnion id) = d}

theorem le_worst_iff {c : ℝ} {b p D : ℕ} :
    D ≤ worstDeficit c b p ↔ ∀ J W, allowed c b p J W →
      D ≤ indexDeficit p (J \ W.biUnion id) := by
  classical
  constructor
  · intro h J W valid
    exact h.trans (Nat.sInf_le ⟨J,W,valid,rfl⟩)
  · intro h
    apply le_csInf
    · refine ⟨_,Ico 1 (p/2),∅,?_,rfl⟩
      simp [allowed]
    · rintro _ ⟨J,W,valid,rfl⟩
      exact h J W valid

theorem eventually_mass_bound (n : ℕ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → halfMass n p ≤ pairCount n := by
  let k (r : Fin n) := 2*(r.val+1)
  filter_upwards [eventually_gt_atTop (univ.sup (fun r : Fin n => cutoff (k r)))] with p big prime
  let : Fact p.Prime := ⟨prime⟩
  apply sum_le_sum
  intro r _
  have cap := endpoint_bound (show 2 ≤ k r by dsimp [k]; omega)
    ((le_sup (f:=fun s : Fin n => cutoff (k s)) (mem_univ r)).trans_lt big)
  rw [← starts_count (show 0 < k r by dsimp [k]; omega)] at cap
  change (starts (k r) p).card/2 ≤ r.val + 1
  dsimp [k] at cap ⊢
  omega

theorem separated_worst_bound (n b : ℕ) {a c : ℝ} (lt : a < c) :
    ∀ᶠ p : ℕ in atTop, p.Prime → Separated a p → halfMass n p ≤ worstDeficit c b p + b := by
  let k (r : Fin n) := 2*(r.val+1)
  filter_upwards [fixed_gaps_separate (2*n) lt,
    eventually_gt_atTop (univ.sup (fun r : Fin n => cutoff (k r)))] with p sep big prime ha
  let : Fact p.Prime := ⟨prime⟩
  have h : halfMass n p - b ≤ worstDeficit c b p := by
    apply le_worst_iff.mpr
    intro J W valid
    have z := half_mass_survives
      (fun r : Fin n => (le_sup (f:=fun s : Fin n => cutoff (k s)) (mem_univ r)).trans_lt big)
      (sep prime ha) J valid.1 W valid.2.2
    have := valid.2.1
    unfold indexDeficit
    dsimp only at z
    omega
  omega

#print axioms allowed
#print axioms indexDeficit
#print axioms worstDeficit
#print axioms le_worst_iff
#print axioms eventually_mass_bound
#print axioms separated_worst_bound
end
end Erdos478.HalfDeficitDensity
