import Green51MixedSumsetFrequencies
import Green51ExponentialTemplateObstruction

/-! # Subexponential menus and a deterministic exponential obstruction -/

open scoped Pointwise

open Finset Real Green53BasisHoles
namespace Green51CrossSumProfiles
open scoped Classical Pointwise

theorem gap_positive : 0<(1/2-exp (-1))/2 := by
  have e : (2:ℝ)<exp 1 := by linarith only [add_one_lt_exp (show (1:ℝ)≠0 by norm_num)]
  have inv : (exp 1)⁻¹<1/2 := by rw [inv_lt_comm₀ (exp_pos _) (by norm_num)];norm_num;exact e
  rw [exp_neg]
  linarith

theorem critical_distance {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G] (A B : Finset G)
    (small : 2*(B+A).card≤Fintype.card G) :
    (1/2-exp (-1))/2≤ mixed_distance B A 1 := by
  have npos : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  have z : ((B+A).card:ℝ)/Fintype.card G≤1/2 := by
    apply (div_le_iff₀ npos).mpr
    have v : 2*((B+A).card:ℝ)≤Fintype.card G := by exact_mod_cast small
    linarith
  have h := sumset_error B A (lam:=1) (by norm_num)
  have low := (abs_le.mp h).1
  linarith

theorem every_sample_fails (r : ℕ) :
    let b := 2^(r+1)
    let G := Cube (b+1) × Cube r
    ∃ D : Finset (Finset G),D.card<2^(b+1) ∧ (∀ A∈D,A.card*b=Fintype.card G) ∧
      mixed_failures D b 1 ((1/2-exp (-1))/2)=univ.powersetCard b := by
  dsimp only
  obtain ⟨D,cap,shape,each⟩ := critical_counterexample r
  refine ⟨D,cap,shape,?_⟩
  ext B
  constructor
  · exact fun h => (mem_filter.mp h).1
  · intro hb
    obtain ⟨A,ha,small⟩ := each B (mem_powersetCard.mp hb).2
    exact mem_filter.mpr ⟨hb,A,ha,critical_distance A B small⟩

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.gap_positive
#print axioms Green51CrossSumProfiles.critical_distance
#print axioms Green51CrossSumProfiles.every_sample_fails
