import Erdos722ReflectedSteinerMoment

/-! A centered variance estimate linear in the mean for sparse Steiner targets. -/
namespace Erdos722.BlockRefinements
open Finset Equiv
noncomputable section

theorem centered_square_sum {G : Type*} [Fintype G] (f : G→ℝ) {μ : ℝ}
    (mean : ∑ g,f g=Fintype.card G*μ) :
    (∑ g,(f g-μ)^2)=(∑ g,(f g)^2)-Fintype.card G*μ^2 := by
  have term (g : G) : (f g-μ)^2=(f g)^2-2*μ*f g+μ^2 := by ring
  simp only [term,sum_add_distrib,sum_sub_distrib,←mul_sum,mean,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem centered_target_variance {X : Type*} [Fintype X] [DecidableEq X]
    {t k : ℕ} {D T : Finset (Finset X)} (d : D.IsBlockDesign t k) (unique : uniqueThrough t T)
    (sizes : ∀ B∈T,B.card=k) (tk : t≤k) (km : k≤Fintype.card X)
    (fresh : 0<(Fintype.card X-k-t).choose (k-t)) :
    let C : ℝ := (Fintype.card X-t).choose (k-t)
    let P : ℝ := (Fintype.card X-k-t).choose (k-t)
    let μ : ℝ := T.card/C
    (∑ g : Perm X,((overlapScore D T g:ℝ)-μ)^2)≤
      (1+(T.card:ℝ)*(1/P-1/C))*(Fintype.card (Perm X)*μ) := by
  let C : ℝ := (Fintype.card X-t).choose (k-t)
  let P : ℝ := (Fintype.card X-k-t).choose (k-t)
  let μ : ℝ := T.card/C
  let f (g : Perm X) : ℝ := overlapScore D T g
  have cp : 0<C := by dsimp [C];exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right km t)
  have pp : 0<P := by dsimp [P];exact_mod_cast fresh
  have first : C*(∑ g,f g)=Fintype.card (Perm X)*(T.card:ℝ) := by
    dsimp only [C,f];exact_mod_cast overlap_first d sizes tk km
  have mean : (∑ g,f g)=Fintype.card (Perm X)*μ := by
    dsimp only [μ];rw [←mul_div_assoc,eq_div_iff cp.ne',mul_comm _ C,first]
  have sec : P*(∑ g,(f g)^2)≤(P+T.card)*(∑ g,f g) := by
    dsimp only [P,f];exact_mod_cast target_second_moment d unique sizes tk
  have up : (∑ g,(f g)^2)≤(P+T.card)*(Fintype.card (Perm X)*μ)/P := by
    rw [le_div_iff₀ pp,mul_comm _ P,←mean];exact sec
  change (∑ g,(f g-μ)^2)≤(1+(T.card:ℝ)*(1/P-1/C))*(Fintype.card (Perm X)*μ)
  rw [centered_square_sum f mean]
  apply (sub_le_sub_right up _).trans_eq
  dsimp only [μ]
  field_simp [pp.ne',cp.ne']
  ring

#print axioms centered_square_sum
#print axioms centered_target_variance
end
end Erdos722.BlockRefinements
