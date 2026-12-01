import Green51ProjectedSurvivorTuples
import Green51CriticalSurvivorRank

/-! # Independence of the first coordinates of all surviving labels -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51BalancedOmissions Green51SparseOrbitCounts Green51LabelledOmissions
open Green51PowerOrbitOptima Green51RandomCubicWindow
open scoped Classical Topology BigOperators

namespace Green51LabelledCoverPaths

theorem rare_weak_projection {V J : ℕ → Type*} [∀ i,AddCommGroup (V i)] [∀ i,Module F (V i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (J i)] (H : (i : ℕ) → Finset (V i))
    (C : (i : ℕ) → Finset (J i)) (n : ℕ → ℕ) {lam : ℝ}
    (scale : Tendsto (fun i => ((H i).card:ℝ)*((C i).card*rate (n i))) atTop (𝓝 lam))
    (rare : Tendsto (fun i => (C i).card*rate (n i)) atTop (𝓝 0)) :
    Tendsto (fun i => event_mean (fun u =>
      weakProjection (H i) (C i) (coinSet ((H i) ×ˢ (C i)) (n i) u))) atTop (𝓝 0) := by
  let cost := fun r i => (∑ d∈range r,(patternCount r d:ℝ)*((H i).card:ℝ)^d)*((C i).card*rate (n i))^r
  refine vanishing_cap cost ?_ (fun r => lower_rank_error scale rare r) scale ?_
  · intro i
    rw [event_card]
    positivity
  · intro i B pos
    have each (r : ℕ) := projected_bernoulli (H i) (C i) r (n i)
    have cap := cap_event ((H i) ×ˢ (C i)) (n i) B pos (weakProjection (H i) (C i))
      (weakEvent (H i) (C i)) (fun r => cost r i) (fun _ h => h)
      (fun r => (event_fintype _ _ _).le.trans (each r))
    apply (event_fintype _ _ _).le.trans
    simpa only [card_product,Nat.cast_mul,mul_assoc] using cap

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)] [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]

theorem horizontal_rate (m e n : ℕ → ℕ) (go : Tendsto m atTop atTop) (hm : ∀ i,2 ≤ m i)
    (dim : ∀ i,Fintype.card (K i)=2^m i) {lam : ℝ}
    (scale : Tendsto (fun i => (Fintype.card (K i):ℝ)*(orbit (K i) (2^(e i+m i)-3)).card/
      (2:ℝ)^(n i)) atTop (𝓝 lam)) :
    Tendsto (fun i => (Fintype.card (K i):ℝ)*rate (n i)) atTop (𝓝 0) := by
  let H := fun i => orbit (K i) (2^(e i+m i)-3)
  have inv : Tendsto (fun i => 1/((H i).card:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero (fun i => by positivity) _ (sparse_index_limit m e go hm dim)
    intro i
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.one_le_sqrt.mpr
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty (K i))
  have product := scale.mul inv
  rw [mul_zero] at product
  convert product using 1
  funext i
  have nz : ((H i).card:ℝ)≠0 := by exact_mod_cast (card_pos.mpr (orbit_nonempty _)).ne'
  change _=(Fintype.card (K i):ℝ)*(H i).card/((2:ℝ)^(n i))*(1/(H i).card)
  unfold rate
  field_simp

theorem graph_horizontal_rank (m e n : ℕ → ℕ) (w : ℕ → F) (go : Tendsto m atTop atTop)
    (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i))
      atTop (𝓝 0)) {lam : ℝ} (positive : 0 < lam)
    (scale : Tendsto (fun i => (Fintype.card (K i):ℝ)*(orbit (K i) (2^(e i+m i)-3)).card/
      (2:ℝ)^(n i)) atTop (𝓝 lam)) :
    let j := fun i => 2^(e i+m i)-3
    Tendsto (fun i => event_mean (fun v => weakProjection (orbit (K i) (j i)) univ
      (rowLabels (n:=n i) (cells (K i) (j i)) (w i) v))) atTop (𝓝 0) := by
  let j := fun i => 2^(e i+m i)-3
  let H := fun i => orbit (K i) (j i)
  let D := fun i => cells (K i) (j i)
  have scaled : Tendsto (fun i => ((H i).card:ℝ)*((univ : Finset (K i)).card*rate (n i))) atTop (𝓝 lam) := by
    convert scale using 1
    funext i
    simp only [H,j,card_univ,rate]
    ring
  have rare := horizontal_rate m e n go hm dim scale
  have model := rare_weak_projection H (fun i => (univ : Finset (K i))) n scaled rare
  have law := sparse_label_variation m e n w go hm dim thin positive scale
  have high := model.add law
  rw [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high
  · intro i
    dsimp only
    rw [event_card]
    positivity
  · intro i
    have h := (abs_le.mp (predicate_variation (rowLabels (n:=n i) (D i) (w i))
      (coinSet (D i) (n i)) (weakProjection (H i) univ))).2
    apply (sub_le_iff_le_add.mp h).trans_eq
    dsimp only
    rw [add_comm]
    exact congrArg₂ (·+·) (event_fintype _ _ _) rfl

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.rare_weak_projection
#print axioms Green51LabelledCoverPaths.horizontal_rate
#print axioms Green51LabelledCoverPaths.graph_horizontal_rank
