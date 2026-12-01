import Green51ShearBudgetAsymptotics

/-! # Sharp generator count for a preselected space of shears -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima
open Green51AdaptiveShearRepair Green51BalancedOmissions Green51SparseCoverTime Green51LabelledCoverPaths
open Green51CubicStoppingTimes
open scoped Classical Topology

namespace Green51ShearLibraries

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)] [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]

theorem sparse_budget (m e : ℕ → ℕ) (go : Tendsto m atTop atTop) (hm : ∀ i,2 ≤ m i)
    (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i)) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ,(∀ i,n i≤2*m i) ∧
      let μ := fun i => loadAt (K i) (m i) (e i) (n i)
      Tendsto μ atTop atTop ∧
      (∃ (t : ℕ → ℕ) (B : (i : ℕ) → Fin (t i) → K i),Tendsto (fun i => (t i:ℝ)/μ i) atTop (𝓝 1) ∧
        ∀ z : (i : ℕ) → (Fin (n i) → (K i)ˣ×K i) → Fin (n i) → K i,
          Tendsto (fun i => event_mean (fun v => ¬physicalLibrary (library (B i)) (m i) (e i) (z i v) v)) atTop (𝓝 0)) ∧
      (∀ (δ : ℝ),0<δ → ∀ (t : ℕ → ℕ),(∀ᶠ i in atTop,(t i:ℝ)≤(1-δ)*μ i) →
        ∀ (B : (i : ℕ) → Fin (t i) → K i) (z : (i : ℕ) → (Fin (n i) → (K i)ˣ×K i) → Fin (n i) → K i),
          Tendsto (fun i => event_mean (fun v => physicalLibrary (library (B i)) (m i) (e i) (z i v) v)) atTop (𝓝 0)) ∧
      (∀ (z : (i : ℕ) → ℕ → K i) (extra : ℕ),
        Tendsto (fun i => prefixChance (z i) (e i) (n i+extra)) atTop (𝓝 0)) := by
  obtain ⟨n,hn,_,grow,full,blind⟩ := sparse_repair_window m e go hm dim thin
  let μ := fun i => loadAt (K i) (m i) (e i) (n i)
  have lim : Tendsto μ atTop atTop := grow
  obtain ⟨mg,small,rel⟩ := margin_limits lim
  obtain ⟨⟨B,good⟩,bad⟩ := offline_budget_window m e n hm dim μ (fun i => margin (μ i)) (fun _ => rfl)
    (fun i => margin_pos _) mg small (full (fun _ _ _ => 0))
  refine ⟨n,hn,lim,⟨_,B,asymptotic_budget lim,good⟩,?_,blind⟩
  intro δ hd t cap
  apply bad
  have inv : Tendsto (fun i => (μ i)⁻¹) atTop (𝓝 0) := lim.inv_tendsto_atTop
  have near : Tendsto (fun i => (μ i)⁻¹+margin (μ i)/μ i) atTop (𝓝 0) := by simpa using inv.add rel
  filter_upwards [cap,lim.eventually_gt_atTop 0,near.eventually (gt_mem_nhds hd)] with i ht hi h
  have width : (1+margin (μ i))/μ i<δ := by simpa only [add_div,one_div] using h
  have slack := (div_lt_iff₀ hi).1 width
  linarith

end Green51ShearLibraries

#print axioms Green51ShearLibraries.sparse_budget
