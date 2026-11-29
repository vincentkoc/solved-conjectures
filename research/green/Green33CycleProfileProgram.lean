import Mathlib

/-! The ordered pair capacities of a finite support form a continuous
relaxation. A row containing exactly a pair and its reverse defines an edge. -/
namespace Green33CycleProfiles
open Finset
variable {I Z : Type*} [Fintype I] [DecidableEq I]

def Edge (R : Z → Finset (I × I)) (a b : I) : Prop :=
  a ≠ b ∧ ∃ z, R z = {(a,b),(b,a)}

def Feasible (R : Z → Finset (I × I)) (w : I → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ ∀ z, 2 ≤ ∑ p∈R z, w p.1*w p.2

def HasCycles (R : Z → Finset (I × I)) : Prop :=
  ∃ σ : Equiv.Perm I, ∀ i, Edge R i (σ i)

omit [Fintype I] in
theorem edge_symm {R : Z → Finset (I × I)} {a b : I} (e : Edge R a b) : Edge R b a := by
  obtain ⟨ne,z,hz⟩ := e
  exact ⟨ne.symm,z,hz.trans (Finset.pair_comm ..)⟩

omit [Fintype I] in
theorem edge_product {R : Z → Finset (I × I)} {w : I → ℝ} (fit : Feasible R w)
    {a b : I} (e : Edge R a b) : 1 ≤ w a*w b := by
  obtain ⟨ne,z,hz⟩ := e
  have bound := fit.2 z
  have neq : (a,b) ≠ (b,a) := fun h => ne (congrArg Prod.fst h)
  rw [hz,sum_pair neq] at bound
  dsimp only at bound
  linarith only [bound,mul_comm (w a) (w b)]

theorem cycle_minimum {R : Z → Finset (I × I)} (cycles : HasCycles R) (w : I → ℝ)
    (fit : Feasible R w) : (Fintype.card I:ℝ) ≤ ∑ i,w i := by
  classical
  obtain ⟨σ,rows⟩ := cycles
  have each (i : I) : 2 ≤ w i+w (σ i) := by
    by_contra! small
    have sq := mul_self_lt_mul_self (add_nonneg (fit.1 i) (fit.1 (σ i))) small
    nlinarith only [sq,edge_product fit (rows i),sq_nonneg (w i-w (σ i))]
  have total := sum_le_sum (s:=univ) (fun i _=>each i)
  rw [sum_add_distrib,Equiv.sum_comp σ w] at total
  simp only [sum_const,card_univ,nsmul_eq_mul] at total
  linarith

theorem deficient_sets {R : Z → Finset (I × I)} (noCycles : ¬ HasCycles R) :
    ∃ L P : Finset I, Disjoint L P ∧ P.card < L.card ∧ ∀ a∈L, ∀ b, Edge R a b → b∈P := by
  classical
  have noHall : ¬ ∀ X : Finset I, X.card ≤ (univ.filter fun b => ∃ a∈X,Edge R a b).card := by
    intro h
    obtain ⟨f,inj,edges⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective (Edge R)).mp h
    exact noCycles ⟨Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩,edges⟩
  push Not at noHall
  obtain ⟨X,h⟩ := noHall
  let N := univ.filter fun b => ∃ a∈X,Edge R a b
  change N.card < X.card at h
  refine ⟨X\N,N\X,disjoint_left.mpr (fun a ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1),?_,?_⟩
  · have h₁ := card_sdiff_add_card_inter X N
    have h₂ := card_sdiff_add_card_inter N X
    rw [inter_comm N X] at h₂
    omega
  · intro a ha b row
    obtain ⟨ax,an⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,a,ax,row⟩,
      fun bx => an (mem_filter.mpr ⟨mem_univ _,b,bx,edge_symm row⟩)⟩

#print axioms edge_product
#print axioms cycle_minimum
#print axioms deficient_sets
end Green33CycleProfiles
