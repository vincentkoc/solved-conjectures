import Erdos133AbelianCapacity
import Erdos133PaddedAdjacency
import Mathlib.Data.Finset.Sym

/-! Two internal steps in an induced abelian Cayley subgraph have an
unordered generator pair as a certificate. No assumption is made on the
neighbors outside the image of the embedding. -/

open Finset Erdos133WalkDefectNorm Erdos133CutMixing Erdos133InternalWalkSurplus
  Erdos133PaddedAdjacency Erdos133AbelianCapacity
open scoped Pointwise

namespace Erdos133InducedCayleyWalks

variable {A V : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
  [Fintype V] [DecidableEq V]

omit [Fintype A] in
theorem pair_count (S : Finset A) : 2*(S+S).card ≤ S.card*(S.card+1) := by
  let plus : Sym2 A → A := Sym2.lift ⟨(·+·), add_comm⟩
  have sub : S+S ⊆ S.sym2.image plus := by
    rintro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hz
    exact mem_image.mpr ⟨s(a,b),mk_mem_sym2_iff.mpr ⟨ha,hb⟩,rfl⟩
  have h := (card_le_card sub).trans card_image_le
  rw [card_sym2,Nat.choose_two_right,Nat.add_sub_cancel] at h
  rw [Nat.mul_comm S.card]
  omega

variable (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
  (e : A ↪ V) (S : Finset A)

omit [DecidableEq A] in
theorem inside_steps (bound : ∀ x,G.degree x ≤ d)
    (rel : ∀ x y,(e x=e y ∨ G.Adj (e x) (e y)) ↔ y-x∈S) (x : A) :
    (S.card:ℝ) ≤ act (weight G d) (mark (univ.image e)) (e x) := by
  classical
  let P := S.image (fun a => e (x+a))
  have pc : P.card=S.card := card_image_of_injective _ (e.injective.comp (add_right_injective x))
  have sub : P ⊆ univ.image e := by
    rintro y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  rw [degree_in,←pc]
  calc
    _ = ∑ _i∈P,(1:ℝ) := by simp
    _ ≤ ∑ y∈P,weight G d (e x) y := by
      apply sum_le_sum
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      exact positive_step G d bound ((rel x (x+a)).mpr (by simpa using ha))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => nonneg_weight G d bound _ _)

theorem supported (rel : ∀ x y,(e x=e y ∨ G.Adj (e x) (e y)) ↔ y-x∈S)
    (x y : A) (outside : e y ∉ (S+S).image (fun a => e (x+a))) :
    internal (weight G d) (univ.image e) (e x) (e y)=0 := by
  classical
  apply sum_eq_zero
  intro z hz
  obtain ⟨b,_,rfl⟩ := mem_image.mp hz
  by_cases f : e x=e b ∨ G.Adj (e x) (e b)
  · have g : ¬(e b=e y ∨ G.Adj (e b) (e y)) := by
      intro g
      apply outside
      refine mem_image.mpr ⟨(b-x)+(y-b),Finset.add_mem_add ((rel x b).mp f) ((rel b y).mp g),?_⟩
      congr 1
      abel
    rw [zero_weight G d (fun h => g (Or.inl h)) (fun h => g (Or.inr h)),mul_zero]
  · rw [zero_weight G d (fun h => f (Or.inl h)) (fun h => f (Or.inr h)),zero_mul]

theorem induced_density (bound : ∀ x,G.degree x ≤ d) (diam : G.diam=2)
    (rel : ∀ x y,(e x=e y ∨ G.Adj (e x) (e y)) ↔ y-x∈S)
    (π : ℝ) (mass : π*Fintype.card V=Fintype.card A) :
    π*((d:ℝ)+1) ≤ 1+(Real.sqrt 2+1-π)*Real.sqrt (((d:ℝ)+1)^2-Fintype.card V) := by
  classical
  let U := univ.image e
  have uc : U.card=Fintype.card A := (card_image_of_injective _ e.injective).trans card_univ
  let coord := Function.invFun e
  have left : Function.LeftInverse coord e := Function.leftInverse_invFun e.injective
  let T := fun i => (S+S).image (fun a => e (coord i+a))
  refine density_bound (weight G d) _ (symmetric G d) (nonneg_weight G d bound)
    (row_sum G d) (covers G d bound diam) U ⟨e 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
    π S.card (by simpa only [uc] using mass) (by positivity) ?_ T ?_ ?_
  · simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=U) (f:=fun _ => (S.card:ℝ)) (g:=fun i => act (weight G d) (mark U) i)
        (by
          intro i hi
          obtain ⟨x,_,rfl⟩ := mem_image.mp hi
          exact inside_steps G d e S bound rel x))
  · intro i _
    have h : 2*(T i).card ≤ S.card*(S.card+1) :=
      (Nat.mul_le_mul_left 2 card_image_le).trans (pair_count S)
    have hr : (2:ℝ)*(T i).card ≤ S.card*((S.card:ℝ)+1) := by exact_mod_cast h
    linarith
  · intro i hi j hj hn
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    apply supported G d e S rel x y
    simpa only [T,left x] using hn

end Erdos133InducedCayleyWalks
