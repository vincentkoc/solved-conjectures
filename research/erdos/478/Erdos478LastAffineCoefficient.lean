import Erdos478ModularBoxCoordinates

/-! Truncate an affine dependence at its last nonzero coefficient. The
remaining coefficients fit in the original box, and their sum is nonzero. -/
namespace Erdos478.AffineEndpointSets
open Finset
noncomputable section

private theorem sum_prefix {s : ℕ} {A : Type*} [AddCommMonoid A] (f : Fin (s+1) → A)
    (m : Fin (s+1)) (zero : ∀ i,m < i → f i=0) :
    ∑ i,f i=(∑ i : Fin s,if i.castSucc < m then f i.castSucc else 0)+f m := by
  classical
  have part (i : Fin (s+1)) : f i=(if i < m then f i else 0)+(if i=m then f i else 0) := by
    rcases lt_trichotomy i m with lt|rfl|gt
    · simp [lt,lt.ne]
    · simp
    · simp [gt.ne',zero i gt]
  calc
    _=∑ i,((if i < m then f i else 0)+(if i=m then f i else 0)) := sum_congr rfl (fun i _ => part i)
    _=_ := by
      rw [sum_add_distrib,Fin.sum_univ_castSucc (fun i => if i < m then f i else 0)]
      simp [(Fin.le_last m).not_gt]

theorem last_relation {p s B : ℕ} (y : Fin (s+1) → ZMod p) (a : Fin s → ℤ)
    (nz : a≠0) (short : ∀ i,(a i).natAbs≤B)
    (linear : ∑ i,(a i:ZMod p)*y i.castSucc=(∑ i,(a i:ZMod p))*y (Fin.last s)) :
    ∃ (m : Fin (s+1)) (b : Fin s → ℤ),(∀ i,(b i).natAbs≤B) ∧ (∑ i,b i)≠0 ∧
      (∀ i,¬i.castSucc < m → b i=0) ∧
      ∑ i,(b i:ZMod p)*y i.castSucc=(∑ i,(b i:ZMod p))*y m := by
  classical
  let w : Fin (s+1) → ℤ := Fin.snoc (α:=fun _ => ℤ) a (-(∑ i,a i))
  have pre (i : Fin s) : w i.castSucc=a i := Fin.snoc_castSucc ..
  have endw : w (Fin.last s)=-(∑ i,a i) := Fin.snoc_last ..
  have total : ∑ i,w i=0 := by rw [Fin.sum_univ_castSucc];simp [pre,endw]
  have weighted : ∑ i,(w i:ZMod p)*y i=0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [pre,endw,Int.cast_neg,Int.cast_sum,neg_mul,linear,add_neg_cancel]
  let E := univ.filter (fun i => w i≠0)
  have non : E.Nonempty := by
    by_contra! empty
    apply nz
    funext i
    by_contra ne
    have mem : i.castSucc∈E := mem_filter.mpr ⟨mem_univ _,(pre i) ▸ ne⟩
    simp only [empty,notMem_empty] at mem
  let m := E.max' non
  have inside : m∈E := max'_mem E non
  have wm : w m≠0 := (mem_filter.mp inside).2
  have after (i : Fin (s+1)) (lt : m < i) : w i=0 := by
    by_contra ne
    have mem : i∈E := mem_filter.mpr ⟨mem_univ _,ne⟩
    exact lt.not_ge (le_max' E i mem)
  let b (i : Fin s) := if i.castSucc < m then a i else 0
  have t := sum_prefix w m after
  simp only [pre,total] at t
  have sum : (∑ i,b i) = -w m := eq_neg_of_add_eq_zero_left t.symm
  have wsum := sum_prefix (fun i => (w i:ZMod p)*y i) m (fun i h => by simp [after i h])
  simp only [weighted,pre] at wsum
  refine ⟨m,b,fun i => by dsimp [b];split;exact short i;exact Nat.zero_le _,fun eq => wm (neg_eq_zero.mp (sum.symm.trans eq)),
    fun i h => if_neg h,?_⟩
  have each (i : Fin s) : (b i:ZMod p)*y i.castSucc =
      (if i.castSucc < m then (a i:ZMod p)*y i.castSucc else 0) := by
    by_cases h : i.castSucc < m <;> simp [b,h]
  rw [sum_congr rfl (fun i _ => each i),←Int.cast_sum,sum,Int.cast_neg,neg_mul]
  exact eq_neg_of_add_eq_zero_left wsum.symm

#print axioms last_relation
end
end Erdos478.AffineEndpointSets
