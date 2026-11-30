import PittelCollisionWindow

/-! # Edge-count control at mean degree at most one -/

open Finset MeasureTheory StableMarriage
open scoped ENNReal
namespace Arxiv.«2406.10319».RankCollisions

theorem last_card_le {n : ℕ} (P : Profile n) (A : Admissibility n) :
    (lastColumns P A).card ≤ (activeRows A).card := by
  classical
  let f (j : Fin n) := if h : ∃ i, lastChoice P A i = some j then h.choose else j
  have pick {j : Fin n} (hj : j ∈ lastColumns P A) : lastChoice P A (f j) = some j := by
    have ex : ∃ i, lastChoice P A i = some j := (mem_filter.mp hj).2
    simpa only [f,dif_pos ex] using ex.choose_spec
  apply card_le_card_of_injOn f
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,j,((last_spec _ _ _ _).mp (pick hj)).1⟩
  · intro j hj k hk eq
    exact Option.some.inj ((pick hj).symm.trans (eq ▸ pick hk))

theorem sparse_edge_bound {n : ℕ} (hn : 0<n) (p : unitInterval)
    (hc : n*(p:ℝ) ≤ 1) :
    marketLaw n p (hyperbolaEvent n p (1/1000)) ≤ ENNReal.ofReal (16/n) := by
  by_cases hp : 0 < (p:ℝ)
  · let c : ℝ := n*(p:ℝ)
    have nr : (0:ℝ) < n := by exact_mod_cast hn
    have cpos : 0<c := mul_pos nr hp
    have c1 : c ≤ Real.sqrt c := Real.le_sqrt_self_iff.mpr hc
    let z := (n:ℝ)*Real.sqrt c/4
    have hz : 0 < z := by dsimp [z]; positivity
    have eq : edgeMean n p = (n:ℝ)*c := by dsimp [edgeMean,c]; ring
    have sub : (assemble n) ⁻¹' hyperbolaEvent n p (1/1000) ⊆
        {x | z ≤ |(edgeCount (assemble n x).2:ℝ)-edgeMean n p|} := by
      intro x hx
      have e := endpoint_budget hx
      have sizes := last_card_le (assemble n x).1 (assemble n x).2
      have r : ((lastColumns (assemble n x).1 (assemble n x).2).card:ℝ) ≤
          (activeRows (assemble n x).2).card := by exact_mod_cast sizes
      change z ≤ |(edgeCount (assemble n x).2:ℝ)-edgeMean n p|
      apply le_trans (b:= (edgeCount (assemble n x).2:ℝ)-edgeMean n p) ?_ (le_abs_self _)
      rw [eq]
      rw [endpoint_scale] at e
      change (3/2-1/1000)*((n:ℝ)*Real.sqrt c)+_ ≤ _ at e
      dsimp only [z]
      linarith only [e,r,mul_le_mul_of_nonneg_left c1 nr.le,mul_nonneg nr.le (Real.sqrt_nonneg c)]
    rw [← rows_measure]
    refine ((measure_mono sub).trans (edge_deviation n p hz)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    rw [eq]
    dsimp only [z]
    rw [div_pow,mul_pow,Real.sq_sqrt cpos.le]
    apply le_of_eq
    field_simp
    <;> ring
  · have empty : hyperbolaEvent n p (1/1000) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => hp h.2.1
    rw [empty,measure_empty]
    exact bot_le

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.last_card_le
#print axioms Arxiv.«2406.10319».RankCollisions.sparse_edge_bound
