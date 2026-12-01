import Erdos133WalkDefectNorm

/-! Mixing inside one arbitrary vertex set, with the density factor
retained on both sides of the centered indicator estimate. -/

open Finset Erdos133WalkDefectNorm

namespace Erdos133CutMixing

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def mark (U : Finset V) (i : V) : ℝ := if i∈U then 1 else 0

theorem marked_sum (U : Finset V) (f : V → ℝ) :
    ∑ i,mark U i*f i = ∑ i∈U,f i := by
  simp only [mark,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter]

theorem mark_mass (U : Finset V) : ∑ i,mark U i=(U.card:ℝ) := by
  simpa using marked_sum U (fun _ => 1)

theorem centered_mass (U : Finset V) (π : ℝ) (mass : π*Fintype.card V=U.card) :
    ∑ i,(mark U i-π)^2=(U.card:ℝ)*(1-π) := by
  have term (i : V) : (mark U i-π)^2=mark U i-mark U i*(2*π)+π^2 := by
    by_cases h:i∈U
    · simp [mark,h]
      ring
    · simp [mark,h]
  simp only [term,sum_add_distrib,sum_sub_distrib,←sum_mul,mark_mass,sum_const,
    card_univ,nsmul_eq_mul]
  nlinarith only [mass,congrArg (fun x:ℝ => x*π) mass]

theorem cut_dot (W : V → V → ℝ) (D : ℝ) (symm : ∀ i j,W i j=W j i)
    (row : ∀ i,∑ j,W i j=D) (U : Finset V) (π : ℝ) (mass : π*Fintype.card V=U.card) :
    ∑ i,(mark U i-π)*act W (fun j => mark U j-π) i =
      (∑ i∈U,act W (mark U) i)-(U.card:ℝ)*π*D := by
  have sh (i : V) : act W (fun j => mark U j-π) i=act W (mark U) i-D*π := by
    simp only [act,mul_sub,sum_sub_distrib,←sum_mul,row]
  have col (v : V) : ∑ i,W i v=D := by simpa only [symm _ v] using row v
  have tot : ∑ i,act W (mark U) i=D*(U.card:ℝ) := by
    simp only [act]
    rw [sum_comm]
    simp only [←sum_mul,col,←mul_sum,mark_mass]
  simp only [sh,sub_mul,mul_sub,sum_sub_distrib,←sum_mul,←mul_sum,marked_sum,
    mark_mass,tot,sum_const,card_univ,nsmul_eq_mul]
  nlinarith only [congrArg (fun x:ℝ => x*(D*π)) mass]

theorem internal_lower (W : V → V → ℝ) (D : ℝ) (symm : ∀ i j,W i j=W j i)
    (row : ∀ i,∑ j,W i j=D) (covers : ∀ i j,1 ≤ square W i j)
    (U : Finset V) (π : ℝ) (mass : π*Fintype.card V=U.card)
    (hd : 0≤D^2-Fintype.card V) :
    (U.card:ℝ)*π*D ≤ (∑ i∈U,act W (mark U) i)+
      ((U.card:ℝ)*(1-π))*Real.sqrt (D^2-Fintype.card V) := by
  let c (i : V) := mark U i-π
  have zero : ∑ i,c i=0 := by
    simp only [c,sum_sub_distrib,mark_mass,sum_const,card_univ,nsmul_eq_mul]
    linarith
  have bound := centered W D symm row covers c zero
  have pos : 0≤∑ i,(c i)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  have cs := sum_mul_sq_le_sq_mul_sq univ c (act W c)
  have sqb : (-(∑ i,c i*act W c i))^2 ≤ ((∑ i,(c i)^2)*Real.sqrt (D^2-Fintype.card V))^2 := by
    rw [neg_sq,mul_pow,Real.sq_sqrt hd]
    exact cs.trans ((mul_le_mul_of_nonneg_left bound pos).trans_eq (by ring))
  have est := le_of_sq_le_sq sqb (mul_nonneg pos (Real.sqrt_nonneg _))
  rw [show (∑ i,c i*act W c i)=_ from cut_dot W D symm row U π mass,
    show (∑ i,(c i)^2)=_ from centered_mass U π mass] at est
  linarith

end Erdos133CutMixing
