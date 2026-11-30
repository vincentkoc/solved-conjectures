import PittelLastChoices
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Measure.Dirac

/-! # Product-row representation of Pittel's finite market law -/

open scoped ENNReal
open MeasureTheory ProbabilityTheory StableMarriage Finset
namespace Arxiv.«2406.10319».RankCollisions

abbrev Rankings (n : ℕ) := Equiv.Perm (Fin n) × Equiv.Perm (Fin n)
abbrev Row (n : ℕ) := Rankings n × (Fin n → Bool)

scoped instance rankingsSpace (n : ℕ) : MeasurableSpace (Rankings n) := ⊤
scoped instance rankingsDiscrete (n : ℕ) : DiscreteMeasurableSpace (Rankings n) := ⟨fun _ => trivial⟩
scoped instance profileDiscrete (n : ℕ) : DiscreteMeasurableSpace (Profile n) := ⟨fun _ => trivial⟩

def assemble (n : ℕ) : (Fin n → Row n) ≃ Profile n × Admissibility n where
  toFun rows := (⟨fun i => (rows i).1.1,fun i => (rows i).1.2⟩,fun ij => (rows ij.1).2 ij.2)
  invFun ω i := ((ω.1.manRank i,ω.1.womanRank i),fun j => ω.2 (i,j))
  left_inv rows := by funext i; rfl
  right_inv ω := rfl

private theorem profile_card (n : ℕ) : Fintype.card (Profile n) = (Fintype.card (Rankings n))^n := by
  let e : Profile n ≃ (Fin n → Rankings n) :=
    { toFun := fun P i => (P.manRank i,P.womanRank i)
      invFun := fun f => ⟨fun i => (f i).1,fun i => (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_congr e

noncomputable def rowLaw (n : ℕ) (p : unitInterval) : Measure (Row n) :=
  (PMF.uniformOfFintype (Rankings n)).toMeasure.prod
    (Measure.pi (fun _ : Fin n => bernoulliMeasure true false p))

instance (n : ℕ) (p : unitInterval) : IsProbabilityMeasure (rowLaw n p) := by
  unfold rowLaw
  infer_instance

private theorem atom_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (μ : Measure α) (ν : Measure β)
    [SigmaFinite ν] (a : α) (b : β) : μ.prod ν {(a,b)} = μ {a} * ν {b} := by
  rw [← Set.singleton_prod_singleton,Measure.prod_prod]

theorem row_atom (n : ℕ) (p : unitInterval) (x : Row n) :
    rowLaw n p {x} = ((Fintype.card (Rankings n):ℝ≥0∞)⁻¹) *
      ∏ j, bernoulliMeasure true false p {x.2 j} := by
  rcases x with ⟨r,b⟩
  rw [rowLaw,atom_prod,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply,Measure.pi_singleton]

theorem market_rows (n : ℕ) (p : unitInterval) :
    Measure.map (assemble n) (Measure.pi fun _ : Fin n => rowLaw n p) = marketLaw n p := by
  classical
  apply Measure.ext_of_singleton
  rintro ⟨P,A⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have pre : (assemble n) ⁻¹' {(P,A)} = {(assemble n).symm (P,A)} := by
    ext x
    change assemble n x = (P,A) ↔ x = (assemble n).symm (P,A)
    exact (assemble n).eq_symm_apply.symm
  rw [pre,Measure.pi_singleton,marketLaw,atom_prod,uniformProfile,Admissibility.law,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply,
    Measure.pi_singleton,profile_card,Nat.cast_pow]
  simp only [row_atom,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,ENNReal.inv_pow,
    Fintype.prod_prod_type]
  rfl

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.row_atom
#print axioms Arxiv.«2406.10319».RankCollisions.market_rows
