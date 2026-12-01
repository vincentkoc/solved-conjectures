import Green51SparseSurvivorRank
import Green51SparseOrbitLabelLaw

/-! # Rank of the actual surviving cubic orbit labels -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51BalancedOmissions Green51SparseOrbitCounts Green51LabelledOmissions
open Green51PowerOrbitOptima Green51RandomCubicWindow
open scoped Topology Classical

namespace Green51LabelledCoverPaths

theorem event_fintype {X : Type*} (i j : Fintype X) (P : X → Prop) :
    @event_mean X i P = @event_mean X j P := by rw [Subsingleton.elim i j]

theorem predicate_variation {α X X' : Type*} [Fintype α] [Fintype X] [Fintype X']
    (Y : X → Finset α) (Z : X' → Finset α) (P : Finset α → Prop) :
    |event_mean (fun x => P (Y x))-event_mean (fun x => P (Z x))| ≤ variation Y Z := by
  classical
  let A := univ.filter P
  have eqY : (fun x => P (Y x))=(fun x => Y x∈A) := by funext x;simp [A]
  have eqZ : (fun x => P (Z x))=(fun x => Z x∈A) := by funext x;simp [A]
  rw [eqY,eqZ]
  exact event_le_variation Y Z A

theorem graph_survivor_rank {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)] (m e n : ℕ → ℕ) (w : ℕ → F)
    (go : Tendsto m atTop atTop) (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i))
      atTop (𝓝 0)) {lam : ℝ} (positive : 0 < lam)
    (scale : Tendsto (fun i => (Fintype.card (K i):ℝ)*(orbit (K i) (2^(e i+m i)-3)).card/
      (2:ℝ)^(n i)) atTop (𝓝 lam)) :
    let D := fun i => cells (K i) (2^(e i+m i)-3)
    Tendsto (fun i => event_mean (fun v => hasDependence (D i) (rowLabels (n:=n i) (D i) (w i) v)))
      atTop (𝓝 0) := by
  let j := fun i => 2^(e i+m i)-3
  let D := fun i => cells (K i) (j i)
  have scaled : Tendsto (fun i => ((D i).card:ℝ)*rate (n i)) atTop (𝓝 lam) := by
    convert scale using 1
    funext i
    simp only [D,cells,card_product,card_univ,Nat.cast_mul,j,rate]
    ring
  have rare := (automatic_scales j m n go dim positive scaled).1
  have law := sparse_label_variation m e n w go hm dim thin positive scale
  have model := sparse_independence D n scaled rare
  have high := model.add law
  rw [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high
  · intro i
    dsimp only
    rw [event_card]
    positivity
  · intro i
    have h := (abs_le.mp (predicate_variation (rowLabels (n:=n i) (D i) (w i))
      (coinSet (D i) (n i)) (hasDependence (D i)))).2
    apply (sub_le_iff_le_add.mp h).trans_eq
    dsimp only
    rw [add_comm]
    exact congrArg₂ (·+·) (event_fintype _ _ _) rfl

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.event_fintype
#print axioms Green51LabelledCoverPaths.predicate_variation
#print axioms Green51LabelledCoverPaths.graph_survivor_rank
