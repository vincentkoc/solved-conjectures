import Green51PhysicalGraphPattern
import Green51SimpleLabelInjection

/-! # Injective triangle counts for the literal binary sumset -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51SlicePoissonHistogram Green51PoissonCayleyMixing
namespace Green51PoissonPatternCounts
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

def triangle_edges : Finset (Fin 3×Fin 3) := {(0,1),(1,2),(0,2)}

theorem triangle_size : triangle_edges.card=3 := by decide

theorem triangle_order (e : Fin 3×Fin 3) (he : e∈triangle_edges) : e.1<e.2 := by
  revert he e;decide

noncomputable def triangle_density {n : ℕ} (A : Finset (Cube n)) : ℝ :=
  ((univ.filter fun f : Fin 3→Cube n => Function.Injective f ∧
    f 0+f 1∈A+A ∧ f 1+f 2∈A+A ∧ f 0+f 2∈A+A).card:ℝ)/((2:ℝ)^n)^3

theorem triangle_product (lam : ℝ) :
    product_density lam triangle_edges (fun _ => false) (fun _ => {0})=(1-exp (-lam))^3 := by
  simp [product_density,triangle_edges,chosen_prob,choose_prob,poisson_mass]

theorem triangle_comparison {n s : ℕ} (A : Finset (Cube n)) (mem : A∈Ω n s) (sz : 2≤ s)
    {lam δ : ℝ} (good : A∉pattern_failures n s 3 lam δ) :
    |triangle_density A-(1-exp (-lam))^3|≤δ+3/(2:ℝ)^n := by
  classical
  let R (_ : Fin 3×Fin 3) := chosen_relation A false ({0}:Finset ℕ)
  have bound : |pattern_density triangle_edges R-(1-exp (-lam))^3|≤δ := by
    rw [←triangle_product lam]
    exact (lt_of_not_ge (fun h => good (mem_filter.mpr ⟨mem,3,triangle_edges,fun _ => false,fun _ => {0},
      triangle_order,triangle_size.le,h⟩))).le
  have large := sz.trans_eq (mem_powersetCard.mp mem).2.symm
  have eq (f : Fin 3→Cube n) : accepts triangle_edges R f ↔
      f 0+f 1∈A+A ∧ f 1+f 2∈A+A ∧ f 0+f 2∈A+A := by
    simp [accepts,triangle_edges,R,chosen_relation,choose_event,mark,zero_iff A large]
  have phys : labeled_density triangle_edges R=triangle_density A := by
    simp [labeled_density,triangle_density,eq,Cube]
  have err := injective_error triangle_edges R
  rw [phys,abs_sub_comm] at err
  have normalize : ((Nat.choose 3 2:ℕ):ℝ)/(Fintype.card (Cube n):ℝ)=3/(2:ℝ)^n := by norm_num [Cube]
  rw [normalize] at err
  exact (abs_sub_le _ (pattern_density triangle_edges R) _).trans ((add_le_add err bound).trans_eq (add_comm ..))

end Green51PoissonPatternCounts

#print axioms Green51PoissonPatternCounts.triangle_edges
#print axioms Green51PoissonPatternCounts.triangle_size
#print axioms Green51PoissonPatternCounts.triangle_order
#print axioms Green51PoissonPatternCounts.triangle_density
#print axioms Green51PoissonPatternCounts.triangle_product
#print axioms Green51PoissonPatternCounts.triangle_comparison
