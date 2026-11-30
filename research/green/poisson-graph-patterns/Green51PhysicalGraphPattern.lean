import Green51PoissonGraphPatterns
import Green51FiniteSumsetEdgeDensity

/-! # Literal sumset adjacency and its complement in finite labeled graph counts -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51SlicePoissonHistogram Green51PoissonCayleyMixing
namespace Green51PoissonPatternCounts
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

noncomputable def ordinary_relation {n : ℕ} (A : Finset (Cube n)) (edge : Bool) (x y : Cube n) : Prop :=
  choose_event edge (x+y∈A+A)

theorem signed_edge_weight {n : ℕ} (A U V : Finset (Cube n)) (large : 2≤A.card) (edge : Bool) :
    (∑ x∈U,∑ y∈V,relation_weight (ordinary_relation A edge) x y)/((2:ℝ)^n)^2=
      if edge then (sumset_edges A U V:ℝ)/((2:ℝ)^n)^2 else area U V-(sumset_edges A U V:ℝ)/((2:ℝ)^n)^2 := by
  classical
  have same (x y : Cube n) : ordinary_relation A edge x y ↔ chosen_relation A (!edge) {0} x y := by
    cases edge <;> simp [ordinary_relation,chosen_relation,choose_event,mark,zero_iff A large]
  simp_rw [relation_weight,same]
  change (∑ x∈U,∑ y∈V,relation_weight (chosen_relation A (!edge) {0}) x y)/_=_
  rw [selected_sum,physical_zero A U V large]
  cases edge <;> simp

theorem ordinary_cut {n s : ℕ} (A U V : Finset (Cube n)) (mem : A∈Ω n s) (sz : 2≤ s) {p δ : ℝ}
    (good : A∉edge_failures n s p δ) (edge : Bool) :
    |(∑ x∈U,∑ y∈V,relation_weight (ordinary_relation A edge) x y)-
      (U.card:ℝ)*V.card*choose_prob edge p|≤δ*(Fintype.card (Cube n):ℝ)^2 := by
  have base : |(sumset_edges A U V:ℝ)/((2:ℝ)^n)^2-area U V*p|≤δ :=
    (lt_of_not_ge (fun h => good (mem_filter.mpr ⟨mem,U,V,h⟩))).le
  rw [show (Fintype.card (Cube n):ℝ)=(2:ℝ)^n by simp [Cube]]
  apply scale_cut (by positivity)
  rw [signed_edge_weight A U V (sz.trans_eq (mem_powersetCard.mp mem).2.symm)]
  change |(if edge then _ else _)-area U V*choose_prob edge p|≤δ
  cases edge with
  | true => simpa [choose_prob] using base
  | false =>
    simp only [Bool.false_eq_true,if_false,choose_prob]
    rw [show area U V-(sumset_edges A U V:ℝ)/((2:ℝ)^n)^2-area U V*(1-p)=
      -((sumset_edges A U V:ℝ)/((2:ℝ)^n)^2-area U V*p) by ring,abs_neg]
    exact base

noncomputable def physical_failures (n s m : ℕ) (p ε : ℝ) : Finset (Finset (Cube n)) :=
  (Ω n s).filter fun A => ∃ (k : ℕ) (E : Finset (Fin k×Fin k)) (edges : Fin k×Fin k→Bool),
    (∀ e∈E,e.1<e.2) ∧ E.card≤ m ∧
      ε≤|pattern_density E (fun e => ordinary_relation A (edges e))-(∏ e∈E,choose_prob (edges e) p)|

theorem physical_transfer {n s m : ℕ} (sz : 2≤ s) {p δ : ℝ} (lo : 0≤p) (hi : p≤1) (dp : 0<δ) :
    physical_failures n s m p (((m:ℝ)+1)*δ)⊆edge_failures n s p δ := by
  intro A hA
  obtain ⟨mem,k,E,b,ordered,card,bad⟩ := mem_filter.mp hA
  by_contra out
  have est := pattern_estimate E (fun e => ordinary_relation A (b e)) (fun e => choose_prob (b e) p)
    ordered (fun e _ => choose_unit _ lo hi) (fun e _ U V => ordinary_cut A U V mem sz out (b e))
  have space : (E.card:ℝ)*δ<((m:ℝ)+1)*δ := mul_lt_mul_of_pos_right
    (lt_of_le_of_lt (by exact_mod_cast card) (lt_add_one _)) dp
  linarith only [space,bad,est]

theorem finite_patterns {n s m : ℕ} (dim : 2≤n) (sz : 2≤ s) (room : s≤2^n)
    {δ K : ℝ} (kp : 0<K) (dp : 0<δ) (cap : δ≤4*K) (floor : 1≤δ*(2:ℝ)^n)
    (budget : (s:ℝ)^2≤K*(2:ℝ)^n) :
    ((physical_failures n s m (1-miss_fraction n s) (((m:ℝ)+1)*(3*δ))).card:ℝ)/((2^n).choose s:ℝ)≤
      2*(2:ℝ)^n*exp (-(δ^2/(16*K))*((2:ℝ)^n/s)) := by
  have nz := tag_nonzero (n:=n) (by omega)
  have bounds := probability_bounds s (atom_test 0) (fun j => by unfold atom_test;split_ifs <;> norm_num) (direction_tag n)
  rw [average_atom,exact_missing _ nz sz] at bounds
  have sub := physical_transfer (n:=n) (m:=m) sz (p:=1-miss_fraction n s) (by linarith) (by linarith)
    (show 0<3*δ by positivity)
  exact (div_le_div_of_nonneg_right (show ((physical_failures n s m _ _).card:ℝ)≤
    (edge_failures n s _ _).card by exact_mod_cast card_le_card sub) (by positivity)).trans
    (finite_edge_tail dim sz room kp dp cap floor budget)

end Green51PoissonPatternCounts

#print axioms Green51PoissonPatternCounts.ordinary_relation
#print axioms Green51PoissonPatternCounts.signed_edge_weight
#print axioms Green51PoissonPatternCounts.ordinary_cut
#print axioms Green51PoissonPatternCounts.physical_failures
#print axioms Green51PoissonPatternCounts.physical_transfer
#print axioms Green51PoissonPatternCounts.finite_patterns
