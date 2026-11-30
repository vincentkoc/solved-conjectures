import EmirpRectangleMass
import EmirpOrientationOscillation

/-! Strict triangles give matching lower bounds for the two orientations of a digit tie. -/
namespace Emirp.Orientation
open Finset

def triangle (W : ℕ) (up : Bool) : Finset (ℕ × ℕ) :=
  ((range W) ×ˢ (range W)).filter fun z => if up then z.1<z.2 else z.2<z.1

theorem triangle_card (W : ℕ) (up : Bool) : (triangle W up).card=W.choose 2 := by
  classical
  have ltCount := (range W).card_product_filter_lt
  cases up with
  | true => simpa [triangle] using ltCount
  | false =>
    have eq : (triangle W false).card=(triangle W true).card :=
      card_equiv (Equiv.prodComm ℕ ℕ) (by intro z; simp [triangle,and_comm])
    simpa [triangle] using eq.trans (by simpa [triangle] using ltCount)

def side (up : Bool) (b n : ℕ) : Prop :=
  n%10=b ∧ (if up then n<reverse10 n else reverse10 n<n)

noncomputable def row (P : ℕ → Prop) (b k : ℕ) := block P (b*10^k) ((b+1)*10^k)

private theorem parent_digit {n H W b i : ℕ} (pos : 0<W) (idx : i<W) (h : n/H=b*W+i) :
    n/(W*H)=b := by
  rw [mul_comm W H,← Nat.div_div_eq_div_mul,h,mul_comm b W,Nat.mul_add_div pos,
    Nat.div_eq_of_lt idx,Nat.add_zero]

theorem triangle_le (b r h : ℕ) (up : Bool) (pos : 0<b) (digit : b<10) :
    boxTotal (triangle (10^r) up) (b*10^r) (b*10^r) (10^h) ≤ row (side up b) b (r+h) := by
  apply rectangle_sum_le _ _ _ _ _ _ _ (by positivity)
  intro z hz n mem
  obtain ⟨pair,ineq⟩ := mem_filter.mp hz
  obtain ⟨i,j⟩ := mem_product.mp pair
  have li := mem_range.mp i
  have lj := mem_range.mp j
  obtain ⟨_,forward,back⟩ := (mem_cell (by positivity)).mp mem
  have nfirst := parent_digit (by positivity) li forward
  have revfirst := parent_digit (by positivity) lj back
  rw [← pow_add] at nfirst revfirst
  have powpos : 0<10^(r+h) := by positivity
  have lower := (Nat.le_div_iff_mul_le powpos).mp nfirst.ge
  have upper := (Nat.div_lt_iff_lt_mul powpos).mp (show n/10^(r+h)<b+1 by omega)
  have small : n<10^((r+h)+1) := by
    rw [pow_succ']
    exact upper.trans_le (Nat.mul_le_mul_right _ digit)
  have last := reverse_leading ((Nat.le_mul_of_pos_left _ pos).trans lower) small
  refine ⟨mem_Ico.mpr ⟨lower,upper⟩,last.symm.trans revfirst,?_⟩
  cases up with
  | false =>
    simp only [Bool.false_eq_true,if_false] at ineq ⊢
    by_contra! bad
    have cmp : n/10^h ≤ reverse10 n/10^h := Nat.div_le_div_right bad
    omega
  | true =>
    simp only [if_true] at ineq ⊢
    by_contra! bad
    have cmp : reverse10 n/10^h ≤ n/10^h := Nat.div_le_div_right bad
    omega

#print axioms Emirp.Orientation.triangle_card
#print axioms Emirp.Orientation.triangle_le

end Emirp.Orientation
