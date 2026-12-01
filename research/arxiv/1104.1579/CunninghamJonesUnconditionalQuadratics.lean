import CunninghamJonesQuadraticBankDegree
import CunninghamJonesDiscriminantIndependence
import CunninghamJonesShiftedGaloisGroups

/-! Unconditional specialization of every finite bank of Jones quadratics. -/
namespace CunninghamChain.JonesQuadraticShifts
open Polynomial Finset Filter JonesMonodromy JonesJointFields MulAction
open scoped Classical
noncomputable section

def coefficient (u a : ℕ) : ℚ := 2*((4:ℚ)^a*u+1)/3

theorem discr_coefficient (u a : ℕ) : quadDisc (coefficient u a)=discrValue u a := by
  unfold quadDisc coefficient discrValue
  ring

theorem shifted_quadratic {t : ℕ} (odd : Odd t) (a : ℕ) :
    shiftedJones 2 t a=monicQuad (coefficient (2^t) a) := by
  have cc := odd_constant_identity (odd.add_even (even_two.mul_right a))
  change 3*(jonesConstant (t+2*a):ℚ)=2*((2:ℚ)^(t+2*a)+1) at cc
  rw [pow_add,pow_mul] at cc
  norm_num only [show (2:ℚ)^2=4 by norm_num] at cc
  have id : (jonesConstant (t+2*a):ℚ)=coefficient (2^t) a := by
    unfold coefficient
    push_cast
    linear_combination (1/3:ℚ)*cc
  rw [shiftedJones,jones_map_as_geom,id]
  simp [geom,monicQuad,Finset.sum_range_succ]
  ring

theorem at_integral_parameter (u : ℕ) (A : Finset ℕ)
    (indep : ∀ B ⊆ A, B.Nonempty → ¬ IsSquare (∏ a ∈ B,discrValue u a)) :
    Module.finrank ℚ (∏ a ∈ A,monicQuad (coefficient u a)).SplittingField=2^A.card :=
  independent_quadratic_degree A ℚ (coefficient u) (by simpa only [discr_coefficient] using indep)

theorem integral_parameter_degree (A : Finset ℕ) :
    ∀ᶠ u : ℕ in atTop, Module.finrank ℚ (∏ a ∈ A,monicQuad (coefficient u a)).SplittingField=2^A.card := by
  filter_upwards [simultaneous_discriminants A] with u h using at_integral_parameter u A h

theorem shifted_quadratic_rank (A : Finset ℕ) : ∀ᶠ t : ℕ in atTop, Odd t →
    Module.finrank ℚ (∏ a ∈ A,shiftedJones 2 t a).SplittingField=2^A.card := by
  have grow := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  filter_upwards [grow.eventually (integral_parameter_degree A)] with t h
  intro odd
  have pol : (∏ a ∈ A,shiftedJones 2 t a)=∏ a ∈ A,monicQuad (coefficient (2^t) a) :=
    Finset.prod_congr rfl (fun a _ => shifted_quadratic odd a)
  exact (congrArg (fun g : ℚ[X] => Module.finrank ℚ g.SplittingField) pol).trans h

theorem individual_quadratic_action (u a : ℕ) :
    Function.Bijective (toPermHom (monicQuad (coefficient u a)).Gal
      ((monicQuad (coefficient u a)).rootSet (monicQuad (coefficient u a)).SplittingField)) := by
  let c := coefficient u a
  have neg : discrValue u a < 0 := by unfold discrValue;exact mul_neg_of_neg_of_pos (by norm_num) (by positivity)
  have ns : ¬IsSquare (quadDisc c) := by rw [discr_coefficient];exact fun h => (not_lt_of_ge h.nonneg) neg
  have irr : Irreducible (monicQuad c) := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [degree_quad];decide)
    intro x hx
    apply ns
    refine ⟨2*x+1,?_⟩
    change (monicQuad c).eval x=0 at hx
    simp [monicQuad] at hx
    unfold quadDisc
    linear_combination -4*hx
  have one := independent_quadratic_degree {a} ℚ (coefficient u) (by
    intro B sub ne
    have eq := Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨ne,fun b h => Finset.mem_singleton.mp (sub h)⟩
    simpa only [eq,Finset.prod_singleton] using ns)
  apply symmetric_of_splitting_degree (Irreducible.separable irr)
  have pol : (∏ b ∈ ({a}:Finset ℕ),monicQuad (coefficient u b))=monicQuad c := Finset.prod_singleton _ _
  simpa only [Finset.card_singleton,pow_one,degree_quad,show Nat.factorial 2=2 by decide] using
    (congrArg (fun g : ℚ[X] => Module.finrank ℚ g.SplittingField) pol).symm.trans one

theorem unconditional_joint_quadratic_action (A : Finset ℕ) : ∀ᶠ t : ℕ in atTop, Odd t →
    Function.Bijective (rootRestrictions 2 t A) ∧
    Module.finrank ℚ (∏ a ∈ A,shiftedJones 2 t a).SplittingField=2^A.card := by
  filter_upwards [shifted_quadratic_rank A] with t rank
  intro odd
  let f := shiftedJones 2 t
  have nz : (∏ a ∈ A,f a)≠0 := Finset.prod_ne_zero_iff.mpr (fun a _ => by change shiftedJones 2 t a ≠ 0;rw [shifted_quadratic odd];exact quad_ne_zero _)
  have degree (a : ℕ) : (f a).natDegree=2 := by change (shiftedJones 2 t a).natDegree=2;rw [shifted_quadratic odd,degree_quad]
  have joint := jointRestriction_bijective f A nz (fun a _ => (degree a).le)
    (show Module.finrank ℚ (∏ a ∈ A,f a).SplittingField= (Nat.factorial 2)^A.card by
      simpa only [show Nat.factorial 2=2 by decide] using rank odd)
  have all (i : A) : Function.Bijective (toPermHom (f i).Gal ((f i).rootSet (f i).SplittingField)) := by
    exact (congrArg (fun g : ℚ[X] => Function.Bijective (toPermHom g.Gal (g.rootSet g.SplittingField)))
      (shifted_quadratic odd i)).mpr (individual_quadratic_action _ _)
  have bij : Function.Bijective (fun z : (i : A) → (f i).Gal =>
      fun i : A => toPermHom (f i).Gal ((f i).rootSet (f i).SplittingField) (z i)) := by
    constructor
    · intro x y h
      exact funext fun i => (all i).1 (congrFun h i)
    · intro y
      choose x hx using fun i => (all i).2 (y i)
      exact ⟨x,funext hx⟩
  exact ⟨bij.comp joint,rank odd⟩

#print axioms integral_parameter_degree
#print axioms unconditional_joint_quadratic_action
end
end CunninghamChain.JonesQuadraticShifts
