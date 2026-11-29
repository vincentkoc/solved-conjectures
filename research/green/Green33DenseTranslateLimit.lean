import Green33DenseTranslateCells
import Green33StrictReduction
import FormalConjectures.GreensOpenProblems.«33»

/-! A simultaneous obstruction for dense translates in near-optimal cyclic sum bases. -/
namespace Green33DenseProgressions
open Finset Green33IntervalBlocks Filter Green33TranslateOverlap
open scoped Pointwise Topology

/-- A menu entry gives a common difference, an anchor budget and a reciprocal
density. The family may include several budgets or densities for one direction. -/
def menuWeight {G : Type*} (F : Finset (G×ℕ×ℕ)) := ∑ p∈F,(p.2.2*p.2.1)^2

noncomputable def menuSites {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (S : Finset G) (F : Finset (G×ℕ×ℕ)) := F.biUnion fun p => explained S p.1 p.2.1 p.2.2

theorem menu_bound {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (S : Finset G) (F : Finset (G×ℕ×ℕ)) :
    (menuSites S F).card ≤ menuWeight F*(18*maxDifference S*S.card) := by
  calc
    _ ≤ ∑ p∈F,(explained S p.1 p.2.1 p.2.2).card := card_biUnion_le
    _ ≤ ∑ p∈F,(p.2.2*p.2.1)^2*(18*maxDifference S*S.card) := by
      apply sum_le_sum
      intro p _
      exact (explained_bound S p.1 p.2.1 p.2.2).trans_eq (by ring)
    _ = _ := (sum_mul ..).symm

/-- At critical size and density-one ordinary coverage a single vanishing
coefficient works simultaneously for every finite menu, even as directions,
budgets, and densities vary with the group. -/
theorem uniform_menus {ι : Type*} {l : Filter ι} (M : ι→ℕ+)
    (A : ∀ i,Finset (ZMod (M i)))
    (grow : Tendsto (fun i => (M i).val) l atTop)
    (size : Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt (M i)) l (𝓝 (Real.sqrt 2)))
    (cover : Tendsto (fun i => (((A i)+(A i)).card:ℝ)/(M i:ℝ)) l (𝓝 1))
    {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ i in l,∀ F : Finset (ZMod (M i)×ℕ×ℕ),
      ((menuSites (A i) F).card:ℝ)/(M i:ℝ) ≤ ε*menuWeight F := by
  have coeff := ((vanishing_max_difference M A grow size cover).mul size).const_mul 18
  simp only [zero_mul,mul_zero] at coeff
  filter_upwards [coeff.eventually_lt_const ep] with i small
  intro F
  have n : 0<(M i:ℝ) := by exact_mod_cast (M i).pos
  change 18*((_/Real.sqrt (M i))*(_/Real.sqrt (M i)))<ε at small
  rw [div_mul_div_comm,←sq,Real.sq_sqrt n.le] at small
  have err : 18*(maxDifference (A i):ℝ)*(A i).card ≤ ε*(M i:ℝ) := by
    field_simp at small
    linarith
  have card : ((menuSites (A i) F).card:ℝ) ≤ (menuWeight F:ℝ)*(18*(maxDifference (A i):ℝ)*(A i).card) := by
    exact_mod_cast menu_bound (A i) F
  apply (div_le_iff₀ n).mpr
  exact card.trans ((mul_le_mul_of_nonneg_left err (by positivity)).trans_eq (by ring))

/-- The original frequent ordinary bases may satisfy the simultaneous
obstruction on the same witnesses and with the original tolerance. -/
theorem green_iff_menu_ceiling : Green33StrictReduction.OrdinaryLimit ↔
    ∀ ε : ℝ,0<ε → ∃ᶠ N : ℕ+ in atTop,∃ A : Finset (ZMod N),A+A=univ ∧
      |(A.card:ℝ)/Real.sqrt N-Real.sqrt 2|<ε ∧ ∀ F : Finset (ZMod N×ℕ×ℕ),
        ((menuSites A F).card:ℝ)/N ≤ ε*menuWeight F := by
  constructor
  · intro g
    have ex (i : ℕ) : ∃ n : ℕ+, i≤n.val ∧ ∃ A : Finset (ZMod n),A+A=univ ∧
        |(A.card:ℝ)/Real.sqrt n-Real.sqrt 2|<1/((i:ℝ)+1) := by
      obtain ⟨n,big,A,full,small⟩ := frequently_atTop.mp (g (1/((i:ℝ)+1)) (by positivity)) (Nat.succPNat i)
      exact ⟨n,(Nat.le_succ i).trans big,A,full,small⟩
    choose M ge A full near using ex
    have grow : Tendsto (fun i => (M i).val) atTop atTop := tendsto_atTop_mono ge tendsto_id
    have size : Tendsto (fun i => ((A i).card:ℝ)/Real.sqrt (M i)) atTop (𝓝 (Real.sqrt 2)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq] using squeeze_zero (fun _ => abs_nonneg _) (fun i => (near i).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have cover : Tendsto (fun i => (((A i)+(A i)).card:ℝ)/(M i:ℝ)) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr
      intro i
      rw [full,card_univ,ZMod.card,div_self (by exact_mod_cast (M i).pos.ne')]
    intro ε ep
    apply frequently_atTop.mpr
    intro n
    obtain ⟨i,⟨cert,close⟩,big⟩ := (((uniform_menus M A grow size cover ep).and
      (Metric.tendsto_nhds.mp size ε ep)).and (grow.eventually_ge_atTop n.val)).exists
    exact ⟨M i,big,A i,full i,by simpa only [Real.dist_eq] using close,cert⟩
  · intro g ε ep
    apply (g ε ep).mono
    rintro N ⟨A,full,close,_⟩
    exact ⟨A,full,close⟩

#check (Green33.green_33 : Green33StrictReduction.OrdinaryLimit)
#print axioms menuWeight
#print axioms menuSites
#print axioms menu_bound
#print axioms uniform_menus
#print axioms green_iff_menu_ceiling
end Green33DenseProgressions
