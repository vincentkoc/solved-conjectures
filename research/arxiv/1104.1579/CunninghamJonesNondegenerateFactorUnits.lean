import Mathlib
/-! Extracting a nondegenerate unit equation from the interpolated coefficients of a monic factor. -/
namespace CunninghamChain.JonesUnitEquations
open Finset Polynomial
open scoped Classical Polynomial
noncomputable section
variable {ι K : Type*} [Field K]

def Nonvanishing (s : Finset ι) (a : ι→K) : Prop :=
  ∀ t⊆s,t.Nonempty → ∑ i∈t,a i ≠ 0

theorem extract_subsum (s : Finset ι) (a : ι→K) (h : ∑ i∈s,a i = 1) :
    ∃ u⊆s,u.Nonempty ∧ ∑ i∈u,a i=1 ∧ Nonvanishing u a := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases nv : Nonvanishing s a
  · exact ⟨s,Subset.rfl,by by_contra e;rw [Finset.not_nonempty_iff_eq_empty.mp e] at h;simp at h,h,nv⟩
  · simp only [Nonvanishing,not_forall,not_not] at nv
    obtain ⟨t,sub,ne,zero⟩:=nv
    have eq:=sum_sdiff sub (f:=a)
    have ss : s\t ⊂ s := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
      intro e
      obtain ⟨i,hi⟩:=ne
      have x:=sub hi
      rw [←e] at x
      exact (mem_sdiff.mp x).2 hi
    have total : ∑ i∈s\t,a i=1 := by rw [zero,add_zero] at eq;exact eq.trans h
    obtain ⟨u,hu,hn,he,hd⟩:=ih _ ss total
    exact ⟨u,hu.trans sdiff_subset,hn,he,hd⟩

def weight (s : Finset ι) (x : ι→K) (i : ι) : K :=
  (∏ j∈s.erase i,(x i-x j))⁻¹

theorem weight_nonzero {s : Finset ι} {x : ι→K} (hx : Set.InjOn x s) {i : ι} (hi : i∈s) :
    weight s x i≠0 := by
  apply inv_ne_zero
  apply prod_ne_zero_iff.mpr
  intro k hk
  obtain ⟨ne,mem⟩:=mem_erase.mp hk
  exact sub_ne_zero.mpr (fun e=>ne (hx mem hi e.symm))

theorem unit_interpolation {A : K[X]} (ha : A.Monic)
    {s : Finset ι} {x : ι→K} (hx : Set.InjOn x s) (hc : s.card=A.natDegree+1) :
    ∃ u⊆s,u.Nonempty ∧ (∑ i∈u,weight s x i*A.eval (x i))=1 ∧
      Nonvanishing u (fun i=>weight s x i*A.eval (x i)) := by
  have dg : (s.card:WithBot ℕ)=A.degree+1 := by rw [degree_eq_natDegree ha.ne_zero,hc];norm_cast
  have eq:=Lagrange.leadingCoeff_eq_sum hx (P:=A) dg
  rw [ha.leadingCoeff] at eq
  apply extract_subsum
  simpa [weight,div_eq_mul_inv,mul_comm] using eq.symm

#print axioms unit_interpolation
end
end CunninghamChain.JonesUnitEquations
