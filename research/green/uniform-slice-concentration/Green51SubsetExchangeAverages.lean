import Green51UniformSliceExtensions

/-! # Averaging the one-point extensions preserves a swap bound -/

open scoped Pointwise

open Finset
namespace Green51UniformSliceConcentration
open scoped Classical BigOperators
variable {ι : Type*} [DecidableEq ι]

def swap_bound (E : Finset ι) (k : ℕ) (w : Finset ι→ℝ) (L : ℝ) : Prop :=
  ∀ T : Finset ι, T⊆E → T.card+1=k → ∀ x∈E\T, ∀ y∈E\T, |w (insert x T)-w (insert y T)|≤L

theorem completion_swap (E : Finset ι) {k : ℕ} (w : Finset ι→ℝ) {L : ℝ} (pos : 0≤L)
    (h : swap_bound E (k+1) w L) : swap_bound E k (completion E w) L := by
  classical
  intro T sub size x hx y hy
  by_cases eq : x=y
  · simpa [eq] using pos
  obtain ⟨xe,xT⟩ := mem_sdiff.mp hx
  obtain ⟨ye,yT⟩ := mem_sdiff.mp hy
  let J := E\insert x (insert y T)
  have xn : x∉J := by simp [J]
  have yn : y∉J := by simp [J]
  have sx : E\insert x T=insert y J := by
    ext z
    by_cases zx : z=x <;> by_cases zy : z=y <;>
      simp only [J,mem_sdiff,mem_insert,zx,zy,true_or,false_or,not_true_eq_false,not_false_eq_true,and_true,and_false,false_and,or_false] <;> aesop
  have sy : E\insert y T=insert x J := by
    ext z
    by_cases zx : z=x <;> by_cases zy : z=y <;>
      simp only [J,mem_sdiff,mem_insert,zx,zy,true_or,false_or,not_true_eq_false,not_false_eq_true,and_true,and_false,false_and,or_false] <;> aesop
  have pts (z : ι) (hz : z∈J) : |w (insert z (insert x T))-w (insert z (insert y T))|≤L := by
    obtain ⟨ze,zother⟩ := mem_sdiff.mp hz
    simp only [mem_insert,not_or] at zother
    have eq' : (insert z T).card+1=k+1 := by simp [zother.2.2,size]
    have p := h (insert z T) (insert_subset ze sub) eq' x
      (mem_sdiff.mpr ⟨xe,by simp [xT,Ne.symm zother.1]⟩) y
      (mem_sdiff.mpr ⟨ye,by simp [yT,Ne.symm zother.2.1]⟩)
    simpa only [insert_comm x z,insert_comm y z] using p
  let D : ℝ := J.card+1
  have dpos : 0<D := by dsimp [D];positivity
  have iden : completion E w (insert x T)-completion E w (insert y T)=
      (∑ z∈J, (w (insert z (insert x T))-w (insert z (insert y T))))/D := by
    simp only [completion,sx,sy,card_insert_of_notMem xn,card_insert_of_notMem yn,
      sum_insert xn,sum_insert yn,Nat.cast_add,Nat.cast_one,←sub_div,sum_sub_distrib,D]
    rw [insert_comm y x]
    ring
  rw [iden,abs_div,abs_of_pos dpos,div_le_iff₀ dpos]
  calc _ ≤ ∑ z∈J, |w (insert z (insert x T))-w (insert z (insert y T))| := abs_sum_le_sum_abs _ _
       _ ≤ ∑ _z∈J,L := sum_le_sum pts
       _ ≤ L*D := by simp [D,mul_add,mul_comm];linarith

end Green51UniformSliceConcentration

#print axioms Green51UniformSliceConcentration.swap_bound
#print axioms Green51UniformSliceConcentration.completion_swap
