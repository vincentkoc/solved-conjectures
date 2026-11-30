import MaxwellOrderedCount
import Mathlib.Data.Fin.Tuple.Sort

/-! # Sharp collinear special case of Maxwell's canonical polynomial bound -/

open Set
namespace Arxiv.«2607.27197».CollinearMaxwell

lemma equilibria_reindex {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space) (e : Equiv.Perm (Fin n)) :
    equilibria (q ∘ e) (a ∘ e) = equilibria q a := by
  have hp : potential (q ∘ e) (a ∘ e) = potential q a := by
    funext x
    exact Equiv.sum_comp e (fun i => q i / dist x (a i))
  have hr : range (a ∘ e) = range a := by rw [range_comp, e.surjective.range_eq, image_univ]
  ext x
  change (x ∉ range (a ∘ e) ∧ _) ↔ (x ∉ range a ∧ _)
  rw [hp,hr]

lemma equilibria_neg {n : ℕ} (q : Fin n → ℝ) (a : Fin n → Space) :
    equilibria (-q) a = equilibria q a := by
  ext x
  rw [mem_equilibria_iff,mem_equilibria_iff]
  simp only [Pi.neg_apply, neg_div, neg_smul, Finset.sum_neg_distrib, neg_eq_zero]

lemma positive_equilibria_encard {n : ℕ} (q s : Fin (n+1) → ℝ) (hq : ∀ i, 0 < q i)
    (hs : Function.Injective s) (o u : Space) (hu : ‖u‖ = 1) :
    (equilibria q (fun i => point o u (s i))).encard = n := by
  classical
  let e := Tuple.sort s
  have hsorted : StrictMono (s ∘ e) :=
    (Tuple.monotone_sort s).strictMono_of_injective (hs.comp e.injective)
  rw [← equilibria_reindex q _ e]
  exact ordered_equilibria_encard (q ∘ e) (s ∘ e) (fun i => hq (e i)) hsorted o u hu

/-- For N ≥ 1 distinct collinear charges with one common strict sign, the pinned equilibrium
set has exactly N − 1 points. No condition on the Hessians is needed. -/
theorem same_sign_collinear_encard {N : ℕ} (hN : 0 < N) (q : Fin N → ℝ) (a : Fin N → Space)
    (ha : Function.Injective a) (hq : (∀ i, 0 < q i) ∨ ∀ i, q i < 0)
    (hline : ∃ o u : Space, ‖u‖ = 1 ∧ ∀ i, ∃ t : ℝ, a i = point o u t) :
    (equilibria q a).encard = ↑(N-1) := by
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨o,u,hu,hl⟩ := hline
    choose s hs using hl
    have he : a = fun i => point o u (s i) := funext hs
    have hi : Function.Injective s := fun i j e => ha ((hs i).trans ((congrArg _ e).trans (hs j).symm))
    rcases hq with hp | hn
    · rw [he]
      exact positive_equilibria_encard q s hp hi o u hu
    · rw [← equilibria_neg q a,he]
      exact positive_equilibria_encard (-q) s (fun i => neg_pos.mpr (hn i)) hi o u hu

#print axioms Arxiv.«2607.27197».CollinearMaxwell.equilibria_reindex
#print axioms Arxiv.«2607.27197».CollinearMaxwell.equilibria_neg
#print axioms Arxiv.«2607.27197».CollinearMaxwell.positive_equilibria_encard
#print axioms Arxiv.«2607.27197».CollinearMaxwell.same_sign_collinear_encard
end Arxiv.«2607.27197».CollinearMaxwell
