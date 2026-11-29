import HosoyaTransitiveRootObstruction
import Mathlib.GroupTheory.Perm.Support

/-! Joint absence for the two quadratic factors of a rootless quartic. -/
namespace Arxiv.«2211.10788».RootObstruction
open Erdos478.FrobeniusCounts MulAction Finset
open scoped Classical
noncomputable section
variable {G : Type*} [Group G]

theorem fixed_two_options (Y : Type*) [Fintype Y] [MulAction G Y] (degree : Fintype.card Y = 2)
    (g : G) : fixedCount Y g = 0 ∨ fixedCount Y g = 2 := by
  classical
  let p := (MulAction.toPermHom G Y) g
  let S := univ.filter (fun x : Y => p x=x)
  let e : fixedBy Y g ≃ S := Equiv.subtypeEquivRight (fun x => by
    simp [S,p,mem_fixedBy])
  have count : fixedCount Y g = S.card :=
    (Nat.card_congr e).trans ((Nat.card_eq_fintype_card).trans (Fintype.card_coe S))
  rw [count]
  by_cases h : p=1
  · right
    simpa [S,h] using degree
  · left
    have c := Equiv.Perm.fixed_point_card_lt_of_ne_one h
    change S.card < Fintype.card Y-1 at c
    omega

variable [Fintype G]

theorem product_mean_lower (Y Z : Type*) [Fintype Y] [Fintype Z] [Nonempty Y] [Nonempty Z]
    [MulAction G Y] [MulAction G Z] :
    1 ≤ uniform G (fun g => (fixedCount Y g:ℝ)*fixedCount Z g) := by
  let Ω := orbitRel.Quotient G (Y × Z)
  let : Nonempty Ω := ⟨Quotient.mk _ (Classical.choice (inferInstance : Nonempty (Y × Z)))⟩
  have eq : uniform G (fun g => (fixedCount Y g:ℝ)*fixedCount Z g) = (Nat.card Ω:ℝ) := by
    convert mean_fixed (G:=G) (Y × Z) using 1
    congr 1
    funext g
    rw [fixed_prod,Nat.cast_mul]
  rw [eq]
  exact_mod_cast (show 1≤Nat.card Ω from Nat.card_pos)

theorem two_quadratic_derangement_bound (Y Z : Type*) [Fintype Y] [Fintype Z]
    [Nonempty Y] [Nonempty Z] [MulAction G Y] [MulAction G Z]
    (dy : Fintype.card Y=2) (dz : Fintype.card Z=2)
    (ty : ∀ x y : Y, ∃ g : G, g • x=y) (tz : ∀ x y : Z, ∃ g : G, g • x=y) :
    1 ≤ 4*uniform G (fun g => if fixedCount Y g=0 ∧ fixedCount Z g=0 then 1 else 0) := by
  let a (g : G) := (fixedCount Y g:ℝ)
  let b (g : G) := (fixedCount Z g:ℝ)
  let c (g : G) := a g*b g
  let z (g : G) : ℝ := if fixedCount Y g=0 ∧ fixedCount Z g=0 then 1 else 0
  let u (_ : G) : ℝ := 1
  have eq : (4:ℝ) • z = c-(2:ℝ) • a-(2:ℝ) • b+(4:ℝ) • u := by
    funext g
    rcases fixed_two_options Y dy g with y|y <;> rcases fixed_two_options Z dz g with x|x <;>
      norm_num [a,b,c,z,u,x,y]
  have h := congrArg (uniform G) eq
  have first : uniform G a=1 := mean_fixed_transitive Y ty
  have second : uniform G b=1 := mean_fixed_transitive Z tz
  have one : uniform G u=1 := uniform_one G
  have joint : 1≤uniform G c := product_mean_lower Y Z
  rw [map_add,map_sub,map_sub,map_smul,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,first,second,one] at h
  change 1≤4*uniform G z
  linarith

#print axioms two_quadratic_derangement_bound
end
end Arxiv.«2211.10788».RootObstruction
