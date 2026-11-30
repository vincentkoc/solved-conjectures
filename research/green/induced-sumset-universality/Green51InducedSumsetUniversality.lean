import Green51GraphCandidateCounts
import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # Induced embeddings of every small graph from a common Fourier bound -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PoissonCayleyMixing Green51PoissonPatternCounts
namespace Green51InducedSumsetUniversality
open scoped Classical Pointwise

noncomputable def sumset_graph {n : ℕ} (A : Finset (Cube n)) : SimpleGraph (Cube n) where
  Adj x y := x≠y ∧ x+y∈A+A
  symm := ⟨fun x y h => ⟨h.1.symm,by simpa [add_comm] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def is_universal {n : ℕ} (A : Finset (Cube n)) (m : ℕ) : Prop :=
  ∀ H : SimpleGraph (Fin m),Nonempty (H ↪g sumset_graph A)

theorem graph_from_labels {n m : ℕ} (A : Finset (Cube n)) (H : SimpleGraph (Fin m))
    (realized : realization univ (fun i j => ordinary_relation A (decide (H.Adj i j))) (fun _ => univ)) :
    Nonempty (H ↪g sumset_graph A) := by
  classical
  obtain ⟨g,_,inj,pattern⟩ := realized
  have one : Function.Injective g := fun _ _ h => inj (mem_univ _) (mem_univ _) h
  refine ⟨{ toFun := g, inj' := one, map_rel_iff' := ?_ }⟩
  intro i j
  change (g i≠g j ∧ g i+g j∈A+A) ↔ H.Adj i j
  by_cases eq : i=j
  · subst j;simp
  · have h := pattern i (mem_univ _) j (mem_univ _) eq
    by_cases b : H.Adj i j <;> simp [ordinary_relation,choose_event,b] at h <;> simp [b,h,one.ne eq]

theorem universal_from_spectrum {n m : ℕ} (A : Finset (Cube n)) {p B β γ η : ℝ}
    (bp : 0<β) (unit : β≤1) (hp : 0<η) (lo : γ+η≤p) (hi : γ+η≤1-p)
    (growth : 1≤(γ-β)*((2:ℝ)^n*β^m))
    (fit : (m:ℝ)*B^2<η^2*((2:ℝ)^n*β^m)^2)
    (spec : ∀ r,|fourier (edge_kernel A p) r|≤B) : is_universal A m := by
  classical
  intro H
  let R (i j : Fin m) := ordinary_relation A (decide (H.Adj i j))
  have sym (i j : Fin m) (x y : Cube n) : R i j x y→R j i y x := by
    by_cases h : H.Adj i j
    · simp [R,ordinary_relation,choose_event,h,h.symm,add_comm]
    · have other : ¬ H.Adj j i := fun e => h e.symm
      simp [R,ordinary_relation,choose_event,h,other,add_comm]
  let N := (2:ℝ)^n
  let F := N*β^m
  let T (l : ℕ) := N*β^(m-l)
  have floor0 : 0<F := by dsimp [F,N];positivity
  have toT (l : ℕ) : F≤T l := by
    dsimp [F,T]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [N];positivity)
    exact pow_le_pow_of_le_one bp.le unit (Nat.sub_le ..)
  have βγ : 0<γ-β := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) growth) floor0.le
  have Bp : 0≤B := (abs_nonneg _).trans (spec 0)
  apply graph_from_labels
  apply greedy_embedding R sym T m ?_ univ (by simp)
  · simp [T,N,Cube]
  · intro S a _ small D inside
    have exp : m-S.card=m-(S.card+1)+1 := by omega
    have step : T S.card=β*T (S.card+1) := by dsimp [T];rw [exp,pow_succ];ring
    have needed : T S.card+1≤γ*T (S.card+1) := by
      rw [step]
      have h := mul_le_mul_of_nonneg_left (toT (S.card+1)) βγ.le
      change 1≤(γ-β)*F at growth
      linarith only [growth,h]
    apply candidate_step R S a D (floor0.trans_le (toT _)) (by linarith only [bp,βγ]) hp inside needed
    · have count : (S.card:ℝ)≤ m := by exact_mod_cast small.le
      exact (mul_le_mul_of_nonneg_right count (sq_nonneg _)).trans_lt
        (fit.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ floor0.le (toT _) 2) (sq_nonneg _)))
    · intro j hj
      let b := decide (H.Adj a j)
      have gap : γ+η≤choose_prob b p := by cases b <;> simp [choose_prob,lo,hi]
      exact deficient_rows (R a j) (D j) hp gap (fun U => signed_jumbled A U (D j) b p Bp spec)

end Green51InducedSumsetUniversality

#print axioms Green51InducedSumsetUniversality.sumset_graph
#print axioms Green51InducedSumsetUniversality.is_universal
#print axioms Green51InducedSumsetUniversality.graph_from_labels
#print axioms Green51InducedSumsetUniversality.universal_from_spectrum
