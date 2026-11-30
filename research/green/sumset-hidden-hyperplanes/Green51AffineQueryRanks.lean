import Green51HiddenNormalFamily
import Green51BinaryTupleCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Unsupported query tuples and the span of their anchored differences -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset Green53BasisHoles
open scoped Classical

noncomputable def joined {d h : ℕ} (D : Finset (Cube d)) (w : Cube d) (u : Fin h → Cube d) :=
  Submodule.span (ZMod 2) (((fun y => y-w) '' (D : Set (Cube d))) ∪ Set.range u)

theorem separate_point {d : ℕ} (U : Submodule (ZMod 2) (Cube d)) {x : Cube d} (hx : x∉U) :
    ∃ f : Normal d,U≤ f.ker ∧ f x≠0 := by
  have hx' : U.mkQ x≠0 := by simpa using hx
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) hx'
  let f : Normal d := LinearMap.pi (fun _ : Fin 1 => l.comp U.mkQ)
  refine ⟨f,fun a ha => ?_,fun e => hl (congrFun e 0)⟩
  change f a=0
  funext i
  change l (U.mkQ a)=0
  rw [show U.mkQ a=0 from (Submodule.Quotient.mk_eq_zero U).mpr ha,map_zero]

theorem votes_positive_iff {d h : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D)
    (a : Fin (h+1) → Cube d) : 0<(votes (fun s : ↥(avoiding D) => s.val) a).card ↔
      a 0-w∉joined D w (fun i : Fin h => a i.succ-a 0) := by
  rw [card_pos]
  let U := joined D w (fun i : Fin h => a i.succ-a 0)
  constructor
  · rintro ⟨S,hS⟩ hx
    obtain ⟨f,hf,nz,car⟩ := (normal_iff hw S.val).mp (mem_filter.mp S.property)
    have nonzero (i : Fin (h+1)) : f (a i-w)≠0 := by
      have g := (votes_iff _ _ _).mp hS i
      rw [←car] at g
      exact (mem_filter.mp g).2
    have leker : U≤ f.ker := by
      apply Submodule.span_le.mpr
      rintro _ (⟨y,hy,rfl⟩|⟨i,rfl⟩)
      · exact hf y hy
      · change f (a i.succ-a 0)=0
        have eq := binary_value (nonzero i.succ) (nonzero 0)
        rw [map_sub,map_sub] at eq
        rw [map_sub,sub_eq_zero]
        exact (sub_left_inj.mp eq)
    exact nonzero 0 (leker hx)
  · intro hx
    obtain ⟨f,ker,hit⟩ := separate_point U hx
    have hf : f∈normalSpace D w := fun y hy => ker (Submodule.subset_span (Or.inl ⟨y,hy,rfl⟩))
    have nz : f≠0 := fun e => hit (by rw [e];rfl)
    have mem := (normal_iff hw (tag w f)).mpr ⟨f,hf,nz,rfl⟩
    refine ⟨⟨tag w f,mem_filter.mpr mem⟩,(votes_iff _ _ _).mpr ?_⟩
    intro i
    refine Fin.cases (mem_filter.mpr ⟨mem_univ _,hit⟩) (fun j => ?_) i
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have z : f (a j.succ-a 0)=0 := ker (Submodule.subset_span (Or.inr ⟨j,rfl⟩))
    rw [map_sub,sub_eq_zero] at z
    simpa only [map_sub,z] using hit

theorem unsupported_criterion {d h : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D)
    (a : Fin (h+1) → Cube d) (pos : 0<(avoiding D).card) :
    likelihood (fun s : ↥(avoiding D) => s.val) a=0 ↔ a 0-w∈joined D w (fun i : Fin h => a i.succ-a 0) := by
  have num : Fintype.card ↥(avoiding D)≠0 := (Fintype.card_coe _).trans_ne pos.ne'
  have crit := not_congr (votes_positive_iff D hw a)
  simp only [not_lt,Nat.le_zero,not_not] at crit
  have ne : avoiding D≠∅ := (Finset.card_pos.mp pos).ne_empty
  simpa [likelihood,num,ne] using crit

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.separate_point
#print axioms Green51HiddenFlatSampling.votes_positive_iff
#print axioms Green51HiddenFlatSampling.unsupported_criterion
