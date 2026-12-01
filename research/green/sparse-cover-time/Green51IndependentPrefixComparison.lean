import Green51AllSparsePrefixProbabilities
import Green51SparseOrbitWindowCenter

/-! # Uniform comparison with the maximum of independent geometric variables -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51PowerOrbitOptima Green51CubicStoppingTimes
open Green51SparseOrbitCounts
open scoped Classical Topology

namespace Green51SparseCoverTime

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def discrepancy (z : ℕ → K) (m e n : ℕ) : ℝ :=
  prefixChance z e n - independentChance (population K m e) n

theorem pair_envelope {x p g : ℝ} (xp : 0 < x) (pn : 0 ≤ p) (gn : 0 ≤ g)
    (pl : 1-x ≤ p) (gl : 1-x ≤ g) (pu : p*(1+x) ≤ 1) (gu : g*(1+x) ≤ 1) :
    |p-g| ≤ x ∧ |p-g| ≤ 1/x := by
  have psmall : p*x ≤ 1 := by nlinarith
  have gsmall : g*x ≤ 1 := by nlinarith
  have p1 : p ≤ 1 := by nlinarith [mul_nonneg pn xp.le]
  have g1 : g ≤ 1 := by nlinarith [mul_nonneg gn xp.le]
  constructor
  · rw [abs_le];constructor <;> linarith
  · have pr := (le_div_iff₀ xp).mpr psmall
    have gr := (le_div_iff₀ xp).mpr gsmall
    rw [abs_le];constructor <;> linarith

theorem discrepancy_bounds {m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m) (z : ℕ → K) (e n : ℕ) :
    let x := (population K m e:ℝ)*rate n
    |discrepancy z m e n| ≤ x ∧ |discrepancy z m e n| ≤ 1/x := by
  have pos := Nat.lt_of_lt_of_le Fintype.card_pos (population_ge K m e)
  obtain ⟨a,b⟩ := prefix_bounds hm dim z e n
  rw [←population_load] at a b
  obtain ⟨c,d⟩ := independent_bounds (population K m e) n
  have non : 0 ≤ independentChance (population K m e) n :=
    pow_nonneg (sub_nonneg.mpr (unit_rate n).2) _
  exact pair_envelope (mul_pos (by exact_mod_cast pos) (unit_rate n).1) (chance_unit z e n).1 non a c b d

theorem discrepancy_window {m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : ℕ → K) (e b : ℕ) :
    let M := population K m e
    |discrepancy z m e (middle M+b)| ≤ 2*rate b ∧
    (b ≤ middle M → |discrepancy z m e (middle M-b)| ≤ rate b) := by
  have pos := Nat.lt_of_lt_of_le Fintype.card_pos (population_ge K m e)
  constructor
  · exact (discrepancy_bounds hm dim z e _).1.trans (upper_load pos b)
  · intro before
    exact (discrepancy_bounds hm dim z e _).2.trans (lower_load pos before)

universe u

theorem uniform_independent {L : ℕ → Type u} [∀ i,Field (L i)] [∀ i,Fintype (L i)]
    [∀ i,CharP (L i) 2] [∀ i,Algebra F (L i)]
    (m e : ℕ → ℕ) (z : ∀ i,ℕ → L i) (grow : Tendsto m atTop atTop)
    (hm : ∀ i,2 ≤ m i) (dim : ∀ i,Fintype.card (L i)=2^m i)
    (thin : Tendsto (fun i => ((orbit (L i) (2^(e i+m i)-3)).card:ℝ)/Fintype.card (L i))
      atTop (𝓝 0)) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ i in atTop,∀ n,|discrepancy (z i) (m i) (e i) n| < δ := by
  have small : Tendsto (fun i => 8/(population (L i) (m i) (e i):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (population_grows m e grow dim)
  filter_upwards [all_prefixes m e z grow hm dim thin (half_pos pos),
    small.eventually_lt_const (half_pos pos)] with i first second
  intro n
  let M := population (L i) (m i) (e i)
  have high : 2 ≤ M := le_trans Fintype.one_lt_card (population_ge _ _ _)
  have get := uniform_power_error (unit_rate n).1.le (unit_rate n).2 high
  have model : |Real.exp (-loadAt (L i) (m i) (e i) n)-independentChance M n| ≤ 8/M := by
    rw [abs_sub_comm,←population_load]
    exact get
  exact lt_of_le_of_lt (abs_sub_le (prefixChance (z i) (e i) n)
    (Real.exp (-loadAt (L i) (m i) (e i) n)) (independentChance M n))
    (by have := first n; change 8/(M:ℝ) < δ/2 at second;linarith)

end Green51SparseCoverTime

#print axioms Green51SparseCoverTime.discrepancy
#print axioms Green51SparseCoverTime.pair_envelope
#print axioms Green51SparseCoverTime.discrepancy_bounds
#print axioms Green51SparseCoverTime.discrepancy_window
#print axioms Green51SparseCoverTime.uniform_independent
