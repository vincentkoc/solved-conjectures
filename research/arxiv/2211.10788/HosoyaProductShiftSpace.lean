import HosoyaAffineFactorClearance
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! Every positive product of affine Hosoya terms satisfies a homogeneous
linear recurrence with constant integer coefficients. -/
namespace Arxiv.«2211.10788».HosoyaQuotients
open Finset HosoyaAffineAlgebra Submodule
open scoped Pointwise Classical
noncomputable section

private def slice (u : AffineSite) (i : ℕ) (t : ℕ) : ℤ := u.side.value (u.offset+u.step*t+i)

private theorem site_space (u : AffineSite) :
    ∃ V : Submodule ℤ (ℕ→ℤ), V.FG ∧ ∀ j : ℕ,(fun t => (u.value (t+j):ℤ))∈V := by
  let V := span ℤ ({slice u 0,slice u 1} : Set (ℕ→ℤ))
  have full (i : ℕ) : slice u i∈V := by
    induction i using Nat.twoStepInduction with
    | zero => exact subset_span (by simp)
    | one => exact subset_span (by simp)
    | more i h0 h1 =>
      have eq : slice u (i+2)=slice u (i+1)+slice u i := by
        funext t
        simp only [slice,Pi.add_apply,←Nat.cast_add,←u.side.value_step,←Nat.add_assoc]
      rw [eq];exact V.add_mem h1 h0
  refine ⟨V,fg_span (Set.toFinite _),fun j => ?_⟩
  convert full (u.step*j) using 1
  ext t
  simp [AffineSite.value,slice,Nat.mul_add,Nat.add_assoc]

theorem product_space (A : List AffineSite) :
    ∃ V : Submodule ℤ (ℕ→ℤ), V.FG ∧ ∀ j : ℕ,(fun t => (values A (t+j):ℤ))∈V := by
  induction A with
  | nil =>
    let I := span ℤ ({(1:ℕ→ℤ)} : Set (ℕ→ℤ))
    refine ⟨I,fg_span_singleton _,fun j => ?_⟩
    change (fun _ : ℕ => (1:ℤ))∈I
    exact subset_span (Set.mem_singleton _)
  | cons u A ih =>
    obtain ⟨V,v,mem⟩ := site_space u
    obtain ⟨T,t,rest⟩ := ih
    refine ⟨V*T,v.mul t,fun j => ?_⟩
    have h := Submodule.mul_mem_mul (mem j) (rest j)
    convert h using 1
    ext n
    simp [values]

theorem integer_recurrence (A : List AffineSite) :
    ∃ D : ℕ, ∃ c : ℕ→ℤ,c D≠0 ∧ ∀ t : ℕ,
      (∑ j∈range D,c j*(values A (t+j):ℤ))+c D*values A (t+D)=0 := by
  classical
  obtain ⟨V,fg,h⟩ := product_space A
  let : Module.Finite ℤ V := Module.Finite.iff_fg.mpr fg
  let v (j : ℕ) : V := ⟨_,h j⟩
  have dep := Module.Finite.not_linearIndependent_of_infinite (R:=ℤ) v
  rw [linearIndependent_iff'] at dep
  push Not at dep
  obtain ⟨S,g,zero,i,hit,nonzero⟩ := dep
  let W := S.filter fun j => g j≠0
  have ne : W.Nonempty := ⟨i,mem_filter.mpr ⟨hit,nonzero⟩⟩
  let D := W.max' ne
  have dm : D∈W := max'_mem ..
  let c := fun j => if j∈W then g j else 0
  refine ⟨D,c,by simpa [c,dm] using (mem_filter.mp dm).2,?_⟩
  intro t
  have atT := congrArg (fun x : V => x.val t) zero
  simp only [Submodule.coe_sum,Finset.sum_apply,SetLike.val_smul,Pi.smul_apply,smul_eq_mul,ZeroMemClass.coe_zero,Pi.zero_apply] at atT
  have sub : W⊆range (D+1) := fun j hj => mem_range.mpr (by have := le_max' W j hj;omega)
  rw [←sum_range_succ]
  calc
    _ = ∑ j∈W,c j*(values A (t+j):ℤ) := (sum_subset sub (by intro j _ miss;simp [c,miss])).symm
    _ = ∑ j∈S,g j*(values A (t+j):ℤ) := by
      simp only [c,ite_mul,zero_mul,sum_ite_mem,inter_self]
      apply sum_subset (filter_subset ..)
      intro j hj miss
      have ej : g j=0 := by by_contra nz;exact miss (mem_filter.mpr ⟨hj,nz⟩)
      simp [ej]
    _ = 0 := atT

#print axioms integer_recurrence
end
end Arxiv.«2211.10788».HosoyaQuotients
