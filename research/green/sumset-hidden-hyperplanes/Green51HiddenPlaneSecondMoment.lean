import Green51HiddenPointTuples

/-! # Second moments of a mixture of equally large hyperplanes -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset
open scoped Classical
variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V] [Nonempty I] [Nonempty V]

theorem vote_squares (h m : ℕ) (s : I → Finset V) (half : ∀ i,(s i).card=2*m)
    (cross : ∀ i j,i≠j → (s i∩s j).card≤ m) :
    (∑ a : Fin h → V,((votes s a).card:ℝ)^2)≤
    (Fintype.card I:ℝ)*(((2:ℝ)*(m:ℝ))^h+((Fintype.card I:ℝ)-1)*(m:ℝ)^h) := by
  have eqn := congrArg (Nat.cast : ℕ → ℝ) (second_votes h s)
  push_cast at eqn
  rw [eqn]
  have term (i j : I) : ((s i∩s j).card:ℝ)^h≤(m:ℝ)^h+
      (if j=i then ((2:ℝ)*m)^h-(m:ℝ)^h else 0) := by
    by_cases eq : j=i
    · subst j
      rw [if_pos rfl,inter_self,half]
      push_cast
      linarith
    · rw [if_neg eq,add_zero]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast cross i j (Ne.symm eq)) _
  have pairs := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => term i j
  apply pairs.trans_eq
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
  ring

theorem likelihood_square (h m : ℕ) (s : I → Finset V) (half : ∀ i,(s i).card=2*m)
    (size : Fintype.card V=4*m) (cross : ∀ i j,i≠j → (s i∩s j).card≤ m) :
    squareError (fun a : Fin h → V => likelihood s a)≤((2:ℝ)^h-1)/(Fintype.card I:ℝ) := by
  let N : ℝ := Fintype.card I
  have pp : 0< N := by dsimp [N];exact_mod_cast Fintype.card_pos (α:=I)
  have mp : 0< m := by have := Fintype.card_pos (α:=V);omega
  let L := fun a : Fin h → V => likelihood s a
  have total := unit_mean h (2*m) s half (by omega)
  change (∑ a,L a)=(Fintype.card (Fin h → V):ℝ) at total
  have point (a : Fin h → V) : (L a-1)^2 = ((2:ℝ)^h/N)^2*((votes s a).card:ℝ)^2-2*L a+1 := by
    dsimp [L,likelihood,N]
    ring
  have b := mul_le_mul_of_nonneg_left (vote_squares h m s half cross) (sq_nonneg ((2:ℝ)^h/N))
  have pop : (Fintype.card (Fin h → V):ℝ)=(4*(m:ℝ))^h := by simp [Fintype.card_fun,size]
  have pos : (0:ℝ)< Fintype.card (Fin h → V) := by exact_mod_cast Fintype.card_pos (α:=Fin h → V)
  unfold squareError
  apply (div_le_iff₀ pos).mpr
  change (∑ a : Fin h → V,(L a-1)^2)≤_
  simp_rw [point]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,total]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [pop]
  have four : (4:ℝ)^h=((2:ℝ)^h)^2 := by
    calc
      (4:ℝ)^h=((2:ℝ)^2)^h := by norm_num
      _ = ((2:ℝ)^h)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  have out : ((2:ℝ)^h/N)^2*(N*((2*(m:ℝ))^h+(N-1)*(m:ℝ)^h))-2*(4*(m:ℝ))^h+
      (4*(m:ℝ))^h=((2:ℝ)^h-1)/N*(4*(m:ℝ))^h := by
    simp only [mul_pow,four]
    field_simp [pp.ne']
    ring
  change _≤((2:ℝ)^h-1)/N*(4*(m:ℝ))^h
  rw [←out]
  linarith only [b]

theorem variation_bound (h m : ℕ) (s : I → Finset V) (half : ∀ i,(s i).card=2*m)
    (size : Fintype.card V=4*m) (cross : ∀ i j,i≠j → (s i∩s j).card≤ m) :
    4*(variation (fun a : Fin h → V => likelihood s a))^2≤((2:ℝ)^h-1)/(Fintype.card I:ℝ) :=
  (quadratic_upper _).trans (likelihood_square h m s half size cross)

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.vote_squares
#print axioms Green51HiddenFlatSampling.likelihood_square
#print axioms Green51HiddenFlatSampling.variation_bound
