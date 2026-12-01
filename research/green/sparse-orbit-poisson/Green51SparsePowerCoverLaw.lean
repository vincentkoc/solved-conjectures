import Green51FrobeniusCriticalScales

/-! # Poisson test-cell counts and the probability of a full graph-sumset cover -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51BalancedOmissions Green51PowerOrbitOptima
open Green51RandomFrobeniusShears Green51RandomCubicWindow Green51EvenRelationCovers
open scoped Classical Topology

namespace Green51SparseOrbitCounts

variable {K : ℕ → Type*} [∀ i,Field (K i)] [∀ i,Fintype (K i)]
    [∀ i,CharP (K i) 2] [∀ i,Algebra F (K i)]

theorem sparse_power_points (m e n : ℕ → ℕ) (w : ℕ → F)
    (go : Tendsto m atTop atTop) (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i))
      atTop (𝓝 0)) {lam : ℝ} (positive : 0 < lam)
    (scale : Tendsto (fun i => (Fintype.card (K i):ℝ)*(orbit (K i) (2^(e i+m i)-3)).card/
      (2:ℝ)^(n i)) atTop (𝓝 lam)) (b : ℕ) :
    Tendsto (fun i => event_mean (fun v : Fin (n i) → (K i)ˣ×K i =>
      survivors (cells (K i) (2^(e i+m i)-3)) (fun p => event (Fin (n i)) p (w i)) v=b))
      atTop (𝓝 (lam^b/b.factorial*Real.exp (-lam))) := by
  let j := fun i => 2^(e i+m i)-3
  have pj (i : ℕ) : 0 < j i := by
    have l : 2 ≤ e i+m i := by have := hm i;omega
    have high := Nat.pow_le_pow_right (by decide : 0 < 2) l
    dsimp [j]
    omega
  have scaled : Tendsto (fun i => ((cells (K i) (j i)).card:ℝ)*rate (n i)) atTop (𝓝 lam) := by
    convert scale using 1
    funext i
    simp only [cells,card_product,card_univ,Nat.cast_mul,j,rate]
    ring
  obtain ⟨rare,remove⟩ := automatic_scales j m n go dim positive scaled
  have mix : Tendsto (fun i => orbitError (K i) (j i)) atTop (𝓝 0) := by
    simpa only [orbitError,j,add_zero] using thin.add (sparse_index_limit m e go hm dim)
  exact unit_point_law j n w lam pj scaled rare mix remove b

theorem physical_fraction {L : Type*} [Field L] [Fintype L] [CharP L 2] [Algebra F L]
    {n m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card L=2^m) (z : Fin n → L) (e : ℕ) :
    ((allCovers z e).card:ℝ)/Fintype.card (Fin n → Lˣ×L) =
      event_mean (fun v : Fin n → Lˣ×L => survivors (cells L (2^(e+m)-3))
        (fun p => event (Fin n) p (-(Algebra.trace F L 1+1))) v=0) := by
  classical
  rw [event_card,count_filter,cover_count hm dim z e]
  apply congrArg (fun S : Finset (Fin n → Lˣ×L) => (S.card:ℝ)/Fintype.card (Fin n → Lˣ×L))
  ext v
  simp only [mem_filter,mem_univ,true_and]

theorem original_cover_law (m e n : ℕ → ℕ) (z : (i : ℕ) → Fin (n i) → K i)
    (go : Tendsto m atTop atTop) (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (K i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (K i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (K i))
      atTop (𝓝 0)) {lam : ℝ} (positive : 0 < lam)
    (scale : Tendsto (fun i => (Fintype.card (K i):ℝ)*(orbit (K i) (2^(e i+m i)-3)).card/
      (2:ℝ)^(n i)) atTop (𝓝 lam)) :
    Tendsto (fun i => ((allCovers (z i) (e i)).card:ℝ)/Fintype.card (Fin (n i) → (K i)ˣ×K i))
      atTop (𝓝 (Real.exp (-lam))) := by
  let w := fun i => -(Algebra.trace F (K i) 1+1)
  have h := sparse_power_points m e n w go hm dim thin positive scale 0
  simpa only [physical_fraction (hm _) (dim _),w,pow_zero,Nat.factorial_zero,Nat.cast_one,
    div_one,one_mul] using h

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.sparse_power_points
#print axioms Green51SparseOrbitCounts.physical_fraction
#print axioms Green51SparseOrbitCounts.original_cover_law
