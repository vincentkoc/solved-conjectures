import Green51DeficientMassSamples

/-! # Event probabilities for empirical representation counts and the tilted law -/

open scoped Pointwise

open Finset Real Green51NearTilingMenus Green51EmptyBinFrontier
namespace Green51NearCoverRigidity
open scoped Classical Pointwise
variable {G : Type*} [Fintype G] [DecidableEq G] [AddGroup G]

noncomputable def observed (B A : Finset G) (S : Finset ℕ) := (sites S B A:ℝ)/(Fintype.card G:ℝ)

theorem event_mono {t : ℝ} (tp : 0<t) {S T : Finset ℕ} (sub : S⊆T) :
    event_mass t S≤event_mass t T :=
  sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (atom_pos tp i).le)

theorem event_union (t : ℝ) (S T : Finset ℕ) :
    event_mass t (S∪T)+event_mass t (S∩T)=event_mass t S+event_mass t T :=
  sum_union_inter

theorem observed_mono (B A : Finset G) {S T : Finset ℕ} (sub : S⊆T) :
    observed B A S≤observed B A T := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ x,sub (mem_filter.mp hx).2⟩)

theorem observed_disjoint (B A : Finset G) {S T : Finset ℕ} (dis : Disjoint S T) :
    observed B A S+observed B A T≤1 := by
  have pos : (0:ℝ)<Fintype.card G := by exact_mod_cast Fintype.card_pos
  unfold observed
  rw [←add_div,div_le_one pos]
  let U := univ.filter (fun x => representation B A x∈S)
  let V := univ.filter (fun x => representation B A x∈T)
  have uv : Disjoint U V := disjoint_left.mpr (fun x hx hy =>
    disjoint_left.mp dis (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  exact_mod_cast (show U.card+V.card≤Fintype.card G by rw [←card_union_of_disjoint uv];exact card_le_univ _)

end Green51NearCoverRigidity

#print axioms Green51NearCoverRigidity.observed
#print axioms Green51NearCoverRigidity.event_mono
#print axioms Green51NearCoverRigidity.event_union
#print axioms Green51NearCoverRigidity.observed_mono
#print axioms Green51NearCoverRigidity.observed_disjoint
