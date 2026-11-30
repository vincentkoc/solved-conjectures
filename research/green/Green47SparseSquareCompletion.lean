import Green47SquareCoreExtension

/-! Complete the countable set of local square requests, one prime square
per stage, with an arbitrary lower bound on the new elements. -/

namespace Green47SparseSquareCompletion

open Finset Filter Green47SquareCoreExtension

def limitSet (X : ℕ → Finset ℕ) : Set ℕ := {a | ∃ n, a∈X n}

noncomputable def allCells (A : Set ℕ) (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  ((fun a : ℕ => (a:ZMod p)) '' A).toFinite.toFinset

theorem mem_all {A : Set ℕ} {p : ℕ} [NeZero p] {x : ZMod p} :
    x∈allCells A p ↔ ∃ a∈A, (a:ZMod p)=x := by simp [allCells]

theorem stage_subset (X : ℕ → Finset ℕ) (p : ℕ) [NeZero p] (n : ℕ) :
    cells (X n) p ⊆ allCells (limitSet X) p := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact mem_all.mpr ⟨a,⟨n,ha⟩,rfl⟩

theorem stabilizes (X : ℕ → Finset ℕ) (mono : Monotone X) (p : ℕ) [NeZero p] :
    ∃ n, allCells (limitSet X) p=cells (X n) p := by
  have ev : ∀ᶠ n : ℕ in atTop, allCells (limitSet X) p ⊆ cells (X n) p := by
    apply (allCells (limitSet X) p).eventually_all.mpr
    intro x hx
    obtain ⟨a,⟨k,ha⟩,rfl⟩ := mem_all.mp hx
    filter_upwards [eventually_ge_atTop k] with n hn
    exact mem_image_of_mem _ (mono hn ha)
  obtain ⟨n,sub⟩ := ev.exists
  exact ⟨n,Subset.antisymm sub (stage_subset X p n)⟩

theorem delay (X : ℕ → Finset ℕ) (mono : Monotone X) (g : ℕ → ℕ) (grow : Monotone g)
    (step : ∀ n y, y∈X (n+1) → y∉X n → g n < y) (n : ℕ) :
    limitSet X ∩ Set.Iic (g n) ⊆ (X n:Set ℕ) := by
  rintro y ⟨⟨j,hj⟩,small⟩
  have all (k : ℕ) (hk : n ≤ k) : y∈X k → y∈X n := by
    induction k, hk using Nat.le_induction with
    | base => exact id
    | succ k hk ih =>
      intro hy
      apply ih
      by_contra old
      exact (not_lt.mpr (le_trans small (grow hk))) (step k y hy old)
  rcases le_total j n with before|after
  · exact mono before hj
  · exact all j after hj

end Green47SparseSquareCompletion

#print axioms Green47SparseSquareCompletion.limitSet
#print axioms Green47SparseSquareCompletion.allCells
#print axioms Green47SparseSquareCompletion.mem_all
#print axioms Green47SparseSquareCompletion.stage_subset
#print axioms Green47SparseSquareCompletion.stabilizes
#print axioms Green47SparseSquareCompletion.delay
