import Green51UniversalTypeExponent
import Green51SharpProductEntropy

/-! # Subgroup attainment for every admissible finite type -/

open scoped Pointwise

open Finset Real Filter Green51ExactTilingMenus
namespace Green51OccupancyTypes
open scoped Classical Pointwise Topology

theorem support_size {a b : ℕ} (bp : 0<b) (m : Fin (a+1) → ℕ) (S : Finset ℕ) (μ : ℕ → ℝ)
    (off : ∀ j∉S,μ j=0) (model : proportions m b=μ) : (occupied m).card≤S.card := by
  apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
  intro j hj
  by_contra miss
  have zero := off j miss
  rw [←model,proportion_apply] at zero
  have pos : m j≠0 := (mem_filter.mp hj).2
  exact (div_ne_zero (by exact_mod_cast pos) (by positivity : (b:ℝ)≠0)) zero

theorem product_poisson_lower (S : Finset ℕ) (μ : ℕ → ℝ) (off : ∀ j∉S,μ j=0) {ε : ℝ} (ep : 0<ε) :
    ∃ N : ℕ,∀ (H K : Type*) [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K] [AddGroup H] [AddGroup K],
      N≤Fintype.card H → N≤Fintype.card K → ∀ (m : Fin (Fintype.card H+1) → ℕ),
      (∑ j,m j)=Fintype.card K → (∑ j,m j*j.val)=Fintype.card K → proportions m (Fintype.card K)=μ →
      exp (Fintype.card K*(-poisson_cost S μ-ε))≤type_fraction (product_tile H K) (Fintype.card K) μ := by
  have half : 0<ε/2 := half_pos ep
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((finite_entropy_limit S μ off).eventually_lt_const (lt_add_of_pos_right _ half))
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lower_cost S.card half)
  refine ⟨max 2 (max n k),?_⟩
  intro H K _ _ _ _ _ _ aN bN m total weight model
  let a := Fintype.card H
  let b := Fintype.card K
  let p := 1/(a:ℝ)
  let q := 1-p
  have big : (1:ℝ)<a := by exact_mod_cast (show 1<Fintype.card H by omega)
  have pp : 0<p := by dsimp [p];positivity
  have qp : 0<q := sub_pos.mpr ((div_lt_one (by linarith)).mpr big)
  have norm : p+q=1 := by dsimp [q];ring
  have low := product_entropy_floor H K m total weight pp qp norm
  rw [model] at low
  have ub := hk b (by dsimp [b];omega) _ (support_size Fintype.card_pos m S μ off model)
  have close : divergence a p q μ<poisson_cost S μ+ε/2 := hn a (by dsimp [a];omega)
  let F := type_fraction (product_tile H K) b μ
  have pos : 0≤F := by dsimp [F,type_fraction];positivity
  have br : 0≤(b:ℝ) := by positivity
  have e : b*divergence a p q μ+ε/2*b≤b*(poisson_cost S μ+ε) := by
    nlinarith only [mul_nonneg br (sub_nonneg.mpr close.le)]
  have h : 1≤F*exp (b*(poisson_cost S μ+ε)) := calc
    _ ≤ F*exp (b*divergence a p q μ)*(factor_bound b)^(occupied m).card := low
    _ ≤ F*exp (b*divergence a p q μ)*exp (ε/2*b) := mul_le_mul_of_nonneg_left ub (mul_nonneg pos (exp_pos _).le)
    _ ≤ _ := by rw [mul_assoc,←exp_add];exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) pos
  change exp (b*(-poisson_cost S μ-ε))≤F
  rw [show b*(-poisson_cost S μ-ε)= -(b*(poisson_cost S μ+ε)) by ring,exp_neg,←one_div]
  exact (div_le_iff₀ (exp_pos _)).mpr h

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.support_size
#print axioms Green51OccupancyTypes.product_poisson_lower
