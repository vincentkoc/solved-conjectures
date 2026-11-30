import Green51HiddenPlaneSecondMoment
import Green51MissingPointIntersections

/-! # Exact squared likelihood error for equally intersecting hyperplanes -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset
open scoped Classical

theorem centered_square {Ω : Type*} [Fintype Ω] [Nonempty Ω] (L : Ω → ℝ) (mean : ∑ a,L a=Fintype.card Ω) :
    squareError L=(∑ a,L a^2)/(Fintype.card Ω:ℝ)-1 := by
  have c : (∑ a,(L a-1)^2)=∑ a,(L a^2-2*L a+1) := sum_congr rfl fun _ _ => by ring
  have p : (0:ℝ)< Fintype.card Ω := by exact_mod_cast Fintype.card_pos (α:=Ω)
  unfold squareError
  rw [c,sum_add_distrib,sum_sub_distrib,←mul_sum,mean]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  field_simp [p.ne']
  ring

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V] [Nonempty I] [Nonempty V]

theorem constant_intersections (h m : ℕ) (s : I → Finset V) (half : ∀ i,(s i).card=2*m)
    (cross : ∀ i j,i≠j → (s i∩s j).card=m) :
    (∑ a : Fin h → V,((votes s a).card:ℝ)^2)=
    (Fintype.card I:ℝ)*(((2:ℝ)*(m:ℝ))^h+((Fintype.card I:ℝ)-1)*(m:ℝ)^h) := by
  have eqn := congrArg (Nat.cast : ℕ → ℝ) (second_votes h s)
  push_cast at eqn
  rw [eqn]
  have term (i j : I) : ((s i∩s j).card:ℝ)^h=(m:ℝ)^h+
      (if j=i then ((2:ℝ)*m)^h-(m:ℝ)^h else 0) := by
    by_cases e : j=i
    · subst j;rw [if_pos rfl,inter_self,half];push_cast;ring
    · rw [if_neg e,cross i j (Ne.symm e),add_zero]
  simp_rw [term]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
  ring

theorem exact_square (h m : ℕ) (s : I → Finset V) (half : ∀ i,(s i).card=2*m)
    (size : Fintype.card V=4*m) (cross : ∀ i j,i≠j → (s i∩s j).card=m) :
    squareError (fun a : Fin h → V => likelihood s a)=((2:ℝ)^h-1)/(Fintype.card I:ℝ) := by
  let N : ℝ := Fintype.card I
  have pp : 0< N := by dsimp [N];exact_mod_cast Fintype.card_pos (α:=I)
  have mp : 0< m := by have := Fintype.card_pos (α:=V);omega
  have mp' : (0:ℝ)< m := by exact_mod_cast mp
  have eqn : (∑ a : Fin h → V,(likelihood s a)^2)=((2:ℝ)^h/N)^2 * ∑ a : Fin h → V,((votes s a).card:ℝ)^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    dsimp [likelihood,N]
    ring
  have four : (4:ℝ)^h=((2:ℝ)^h)^2 := by
    calc
      (4:ℝ)^h=((2:ℝ)^2)^h := by norm_num
      _ = ((2:ℝ)^h)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  rw [centered_square _ (unit_mean h (2*m) s half (by omega)),eqn,constant_intersections h m s half cross,
    Fintype.card_fun,Fintype.card_fin,size]
  push_cast
  change ((2:ℝ)^h/N)^2*(N*((2*(m:ℝ))^h+(N-1)*(m:ℝ)^h))/(4*(m:ℝ))^h-1=_
  change _=((2:ℝ)^h-1)/N
  simp only [mul_pow,four]
  field_simp [pp.ne',mp'.ne']
  ring

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.centered_square
#print axioms Green51HiddenFlatSampling.constant_intersections
#print axioms Green51HiddenFlatSampling.exact_square
