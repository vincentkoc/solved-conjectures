import HosoyaCoindexSourceRoots
import HosoyaFullSourceMotion
import HosoyaCoindexRankTest
import HosoyaFiniteTowerDensity

/-! A full source fibre tests the coindex. The target fibre is necessary for a canonical divisor. -/
namespace Arxiv.«2211.10788».HosoyaCoindexFibres
open Polynomial Finset DicksonDivisors DicksonModels HosoyaGlobalRank Erdos478
open Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

theorem source_model_card (p n : ℕ) :
    primeRoots (model ℤ n false) p=Nat.card {x : ZMod p // D n x=(-3)} := by
  let same (x : ZMod p) : (model ℤ n false).eval₂ (Int.castRingHom (ZMod p)) x=0 ↔
      D n x=(-3) := by
    rw [←eval_map,model_map]
    simp only [model,Bool.false_eq_true,if_false,eval_sub,eval_C,sub_eq_zero,D]
  exact Nat.card_congr ((Equiv.refl (ZMod p)).subtypeEquiv same)

theorem rank_iff_full {p : ℕ} [hp : Fact p.Prime] (large : 11<p) {n : ℕ} (pos : 0<n) :
    rankTest n p ↔ primeRoots (model ℤ n false) p=n := by
  rw [source_model_card,all_source_iff large pos,coindex_factor_iff large]

def coindexEvent (n : ℕ) (joint : Bool) (p : ℕ) : Prop :=
  11<p ∧ rankTest n p ∧ (joint=true → ∃ y : ZMod p, 11*D n y=27)

theorem event_weight {p n : ℕ} [Fact p.Prime] (large : 11<p) (pos : 0<n) (joint : Bool) :
    (if coindexEvent n joint p then (1:ℝ) else 0)=
      statistic n joint (fun b => primeRoots (model ℤ n b) p) := by
  have target : 0<primeRoots (model ℤ n true) p ↔ ∃ y : ZMod p,11*D n y=27 := by
    simpa using model_roots (p:=p) pos (by omega) true
  simp only [coindexEvent,large,true_and,rank_iff_full large pos,statistic,target]

theorem divisor_passes {p n : ℕ} [Fact p.Prime] (large : 11<p) (pos : 0<n)
    (src : rankTest n p) (term : ∃ i,p∣lucasFibonacciSum i) : coindexEvent n true p := by
  have eq := (rank_iff_full large pos).mp src
  have someRoot := (model_roots pos (by omega : p≠11) false).mp (eq.symm ▸ pos)
  exact ⟨large,src,fun _ => (preimage_tests_iff p).mpr term n (by simpa using someRoot)⟩

#print axioms rank_iff_full
#print axioms divisor_passes
end
end Arxiv.«2211.10788».HosoyaCoindexFibres
