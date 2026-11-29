import Green33CycleProfileProgram

/-! A Hall deficit lowers the uniform profile by changing the weights on
two disjoint sets. All rows with at least three ordered pairs have slack. -/
namespace Green33CycleProfiles
open Finset
variable {I Z : Type*} [Fintype I] [DecidableEq I]

theorem discount {R : Z → Finset (I × I)} (noCycles : ¬ HasCycles R) :
    ∃ (t : ℝ) (w : I → ℝ), 7/8 ≤ t ∧ (∀ i,t ≤ w i) ∧
      (∀ a b, Edge R a b → 1 ≤ w a*w b) ∧ ∑ i,w i < (Fintype.card I:ℝ) := by
  classical
  obtain ⟨L,P,disj,lt,neighbors⟩ := deficient_sets noCycles
  let k : ℝ := Fintype.card I
  let δ : ℝ := 1/(8*(k+1))
  let t : ℝ := 1-δ
  have kn : 0≤k := Nat.cast_nonneg _
  have den : 0<8*(k+1) := by linarith
  have dp : 0<δ := one_div_pos.mpr den
  have de : δ*(8*(k+1))=1 := by exact div_mul_cancel₀ 1 den.ne'
  have dk : 0 ≤ δ*k := mul_nonneg dp.le kn
  have tmin : 7/8≤t := by dsimp only [t]; nlinarith only [de,dk]
  have tp : 0<t := by linarith
  have under : t<1 := by dsimp only [t]; linarith
  have up : 1≤1/t := (le_div_iff₀ tp).mpr (by linarith)
  let w (i:I) : ℝ := 1 + (if i∈L then t-1 else 0) + (if i∈P then 1/t-1 else 0)
  have low (i:I) (hi:i∈L) : w i=t := by
    have h : i∉P := fun hp => disjoint_left.mp disj hi hp
    simp [w,hi,h]
  have high (i:I) (hi:i∈P) : w i=1/t := by
    have h : i∉L := fun hl => disjoint_left.mp disj hl hi
    simp [w,hi,h]
  have other (i:I) (hi:i∉L) : 1≤w i := by
    by_cases h:i∈P
    · rw [high i h];exact up
    simp [w,hi,h]
  have products (a b:I) (row:Edge R a b) : 1≤w a*w b := by
    by_cases al : a∈L
    · rw [low a al,high b (neighbors a al b row),mul_one_div_cancel tp.ne']
    by_cases bl : b∈L
    · rw [low b bl,high a (neighbors b bl a (edge_symm row)),one_div_mul_cancel tp.ne']
    exact one_le_mul_of_one_le_of_one_le (other a al) (other b bl)
  refine ⟨t,w,tmin,fun i => ?_,products,?_⟩
  · by_cases hi:i∈L
    · exact (low i hi).ge
    exact under.le.trans (other i hi)
  have sum : (∑ i,w i)=k+L.card*(t-1)+P.card*(1/t-1) := by
    simp only [w,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sum_ite_mem,
      univ_inter,k]
  have lcap : (L.card:ℝ) ≤ k := by
    dsimp only [k]
    exact_mod_cast L.card_le_univ
  have gap : (P.card:ℝ)+1 ≤ L.card := by exact_mod_cast lt
  have pt : (P.card:ℝ) < t*L.card := by
    dsimp only [t]
    nlinarith only [gap,mul_le_mul_of_nonneg_left lcap dp.le,de,dp,dk]
  have save : 0 < (1-t)*(t*L.card-P.card) := mul_pos (sub_pos.mpr under) (sub_pos.mpr pt)
  rw [sum]
  change k+_+_ < k
  apply (mul_lt_mul_iff_left₀ tp).mp
  have inv : 1/t*t=1 := div_mul_cancel₀ 1 tp.ne'
  nlinarith only [save,congrArg (fun x:ℝ => (P.card:ℝ)*x) inv]

#print axioms discount
end Green33CycleProfiles
