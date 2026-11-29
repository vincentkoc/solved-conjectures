import ThetaHardyPrimeExceptionFilter
import Mathlib.Data.Nat.Find

/-! A slowly widening cutoff spends a prescribed unbounded budget on the fixed-cutoff prime exceptions. -/
noncomputable section
open Real Filter Topology Finset
namespace Arxiv.«2501.03234».ThetaHardyBandDiagonal
open ThetaPrimeDensity ThetaHardyPrimeExceptionFilter

def cost (C : ℕ → ℝ) (k : ℕ) := ∑ j∈Icc 1 k,C j

def stage (C : ℕ → ℝ) (u : ℕ → ℝ) (N : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun j => j=0 ∨ cost C j≤u n ∧ N j≤n) n

lemma valid {C u N n} (hn : stage C u N n≠0) :
    cost C (stage C u N n)≤u n ∧ N (stage C u N n)≤n := by
  have h : stage C u N n=0 ∨ cost C (stage C u N n)≤u n ∧ N (stage C u N n)≤n :=
    Nat.findGreatest_spec (P:=fun j => j=0 ∨ cost C j≤u n ∧ N j≤n) (Nat.zero_le n) (Or.inl rfl)
  exact h.resolve_left hn

lemma increasing (C : ℕ → ℝ) (N : ℕ → ℕ) {u : ℕ → ℝ} (hu : Monotone u) : Monotone (stage C u N) := by
  intro m n mn
  apply (Nat.findGreatest_mono_right _ mn).trans
  apply Nat.findGreatest_mono_left
  intro k h
  exact h.imp_right fun ⟨a,b⟩ => ⟨a.trans (hu mn),b.trans mn⟩

theorem grows (C N) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) : Tendsto (stage C u N) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [hu.eventually_ge_atTop (cost C k),eventually_ge_atTop (N k),eventually_ge_atTop k] with n c a b
  exact Nat.le_findGreatest b (Or.inr ⟨c,a⟩)

def diagonal (w : ℕ → ℕ) (P : ℕ → ℕ → Prop) (n : ℕ) := w n≠0 ∧ P (w n) n

theorem exceptions {P : ℕ → ℕ → Prop} {C u : ℕ → ℝ} (N : ℕ → ℕ) (hu : Monotone u) (upos : ∀ n,0≤u n)
    (h : ∀ j X : ℕ,2≤X → ((primeSet (P j) X).card:ℝ)≤C j*X/(log X)^2) (X : ℕ) (x : 2≤X) :
    ((primeSet (diagonal (stage C u N) P) X).card:ℝ)≤u X*X/(log X)^2 := by
  classical
  let w := stage C u N
  have sub : primeSet (diagonal w P) X⊆(Icc 1 (w X)).biUnion fun j => primeSet (P j) X := by
    intro n hn
    obtain ⟨le,pr,nonzero,ex⟩ := mem.mp hn
    exact mem_biUnion.mpr ⟨w n,mem_Icc.mpr ⟨by omega,increasing C N hu le⟩,mem.mpr ⟨le,pr,ex⟩⟩
  have bd : ((primeSet (diagonal w P) X).card:ℝ) ≤ ∑ j∈Icc 1 (w X),((primeSet (P j) X).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  apply bd.trans
  have budget : cost C (w X)≤u X := by
    by_cases z : w X=0
    · simpa [cost,z] using upos X
    exact (valid z).1
  calc
    _ ≤ ∑ j∈Icc 1 (w X),C j*X/(log X)^2 := sum_le_sum fun j _ => h j X x
    _ = cost C (w X)*X/(log X)^2 := by rw [cost,sum_mul,sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg _)) (sq_nonneg _)

end Arxiv.«2501.03234».ThetaHardyBandDiagonal
#print axioms Arxiv.«2501.03234».ThetaHardyBandDiagonal.exceptions
#print axioms Arxiv.«2501.03234».ThetaHardyBandDiagonal.grows
