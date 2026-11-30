import Green74PrimeGridRankTransfer
import FormalConjectures.GreensOpenProblems.«74»

/-! Prime grid representatives of an affine chart preserve plane exclusion. -/

namespace Green74IntegralChartPlanes

open Module Submodule Finset

variable {p d : ℕ} [Fact p.Prime]

/-- The standard representatives in the original one-based grid. -/
def point (y : Fin d → ZMod p) (j : Fin d) : ℕ := (y j).val+1

theorem inj : Function.Injective (point (p := p) (d := d)) := by
  intro y z eq
  funext j
  apply ZMod.val_injective p
  exact Nat.add_right_cancel (congrFun eq j)

theorem in_grid (y : Fin d → ZMod p) :
    point y ∈ Fintype.piFinset (fun _ : Fin d => Icc 1 p) := by
  apply Fintype.mem_piFinset.mpr
  intro j
  exact mem_Icc.mpr ⟨Nat.succ_pos _,ZMod.val_lt _⟩

/-- For points in an affine plane over the reals, the prime reductions of
their differences have linear span of dimension at most two. -/
theorem differences {ι : Type*} (y : ι → Fin d → ZMod p) (o : ι)
    (cop : Coplanar ℝ (Set.range fun i => Green74.embed (point (y i)))) :
    finrank (ZMod p) (span (ZMod p) (Set.range fun i => y i-y o)) ≤ 2 := by
  let D (i : ι) (j : Fin d) : ℤ := ((y i j).val : ℤ)-(y o j).val
  have prime : (fun i j => (D i j : ZMod p)) = (fun i => y i-y o) := by
    funext i j
    simp [D]
  have realEq (i : ι) : (fun j => (D i j : ℝ)) =
      Green74.embed (point (y i)) -ᵥ Green74.embed (point (y o)) := by
    funext j
    change ((D i j : ℤ):ℝ) = ((point (y i) j : ℕ):ℝ)-((point (y o) j : ℕ):ℝ)
    simp [D,point]
  have sub : span ℝ (Set.range fun i j => (D i j : ℝ)) ≤
      vectorSpan ℝ (Set.range fun i => Green74.embed (point (y i))) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (fun j => (D i j : ℝ)) ∈ _
    rw [realEq i]
    exact vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self o)
  have lift := Green74PrimeGridRankTransfer.dimension (p := p) D
  rw [prime] at lift
  exact lift.trans ((Submodule.finrank_mono sub).trans cop.finrank_le_two)

/-- Homogenizing an affine plane adds at most one linear dimension. -/
theorem homogenize {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (y : ι → W) (o : ι)
    (small : finrank K (span K (Set.range fun i => y i-y o)) ≤ 2) :
    ∃ U : Submodule K (K × W), finrank K U ≤ 3 ∧ ∀ i, ((1:K),y i) ∈ U := by
  classical
  let D := span K (Set.range fun i => y i-y o)
  let M := D.map (LinearMap.inr K K W)
  let H := span K ({((1:K),y o)} : Set (K × W))
  have one : finrank K H ≤ 1 := (finrank_span_le_card _).trans (by simp)
  have two : finrank K M ≤ 2 := (Submodule.finrank_map_le _ D).trans small
  refine ⟨H ⊔ M,?_,?_⟩
  · have := Submodule.finrank_sup_add_finrank_inf_eq H M
    omega
  · intro i
    have h₀ : ((1:K),y o) ∈ H := subset_span (Set.mem_singleton _)
    have v : ((0:K),y i-y o) ∈ M :=
      ⟨y i-y o,subset_span (Set.mem_range_self i),rfl⟩
    simpa using Submodule.add_mem_sup h₀ v

end Green74IntegralChartPlanes

#print axioms Green74IntegralChartPlanes.point
#print axioms Green74IntegralChartPlanes.inj
#print axioms Green74IntegralChartPlanes.in_grid
#print axioms Green74IntegralChartPlanes.differences
#print axioms Green74IntegralChartPlanes.homogenize
