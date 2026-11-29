import Erdos478CanonicalAnchorQuotients
import Erdos478QuotientDeterminantHeights

/-! # Recovery of both actual indices and the anchor from an oriented quotient -/
namespace Erdos478.AnchorQuotients.Anchor
variable {ℓ v p : ℕ}

def ordered (a : Anchor ℓ v p) (i j : ℕ) : Label ℓ v :=
  if f : i < j then .forward (a.coord i (j-i) (by omega))
  else
    if b : j < i then .backward (a.coord j (i-j) (by omega))
    else .one

theorem ordered_ne_one (a : Anchor ℓ v p) {i j : ℕ} (h : i≠j) : a.ordered i j≠.one := by
  rcases lt_or_gt_of_ne h with lt | gt
  · simp [ordered,lt]
  · simp [ordered,gt,gt.not_gt]

theorem ordered_value [Fact p.Prime] (a : Anchor ℓ v p) {i j : ℕ} (hi : a.s+i<p) (hj : a.s+j<p) :
    (a.ordered i j).value p=(((a.s+j).factorial:ℕ):ZMod p)/(a.s+i).factorial := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · rw [ordered,dif_pos lt]
    have s : a.s+i+(j-i)=a.s+j := by omega
    simpa only [s] using a.forward_value i (j-i) (by omega) (by omega)
  · simp [ordered,Label.value,Label.num,Label.den,factorial_ne_zero hi]
  · rw [ordered,dif_neg gt.not_gt,dif_pos gt]
    have s : a.s+j+(i-j)=a.s+i := by omega
    simpa only [s] using a.backward_value j (i-j) (by omega) (by omega)

theorem ordered_recover [Fact p.Prime] {a b : Anchor ℓ v p} {i j k l : ℕ} (ne : i≠j) (ne' : k≠l)
    (eq : a.ordered i j=b.ordered k l) : a=b ∧ i=k ∧ j=l := by
  rcases lt_or_gt_of_ne ne with f | g <;> rcases lt_or_gt_of_ne ne' with f' | g'
  · simp only [ordered,dif_pos f,dif_pos f',Label.forward.injEq] at eq
    obtain ⟨ab,left,gaps⟩ := coord_injective _ _ eq
    exact ⟨ab,left,by omega⟩
  · simp [ordered,f,g',g'.not_gt] at eq
  · simp [ordered,g,g.not_gt,f'] at eq
  · simp only [ordered,dif_neg g.not_gt,dif_neg g'.not_gt,dif_pos g,dif_pos g',Label.backward.injEq] at eq
    obtain ⟨ab,right,gaps⟩ := coord_injective _ _ eq
    exact ⟨ab,by omega,right⟩

theorem coord_fits (a : Anchor ℓ v p) {Q H i h : ℕ} (q : a.q≤Q)
    (hi : i<H) (hh : h≤H) (pos : 0<h) : (a.coord i h pos).Fits Q H := by
  refine ⟨q,?_,hh⟩
  change a.t+a.q*i≤Q*H
  calc a.t+a.q*i ≤ a.q*(i+1) := by rw [Nat.mul_succ,Nat.add_comm];exact Nat.add_le_add_left a.proper.le _
       _ ≤ Q*H := Nat.mul_le_mul q hi

theorem ordered_fits (a : Anchor ℓ v p) {Q H i j : ℕ} (q : a.q≤Q) (hi : i≤H) (hj : j≤H) :
    (a.ordered i j).Fits Q H := by
  unfold ordered
  split_ifs with f g
  · exact a.coord_fits q (by omega) (by omega) _
  · exact a.coord_fits q (by omega) (by omega) _
  · trivial

/-- Every nonidentity oriented ratio has a unique anchor and ordered pair of indices,
simultaneously in all windows with the stated denominator and span bounds. -/
theorem exact_quotient_recovery [Fact p.Prime] (prime : ℓ.Prime) (hv : 0<v) {Q H : ℕ}
    (q : 0<Q) (h : 0<H) (large : (scale Q H)^2<p)
    {a b : Anchor ℓ v p} {i j k l : ℕ} (qa : a.q≤Q) (qb : b.q≤Q)
    (ia : i≤H) (ja : j≤H) (kb : k≤H) (lb : l≤H)
    (va : a.s+H<p) (vb : b.s+H<p) (ne : i≠j) (ne' : k≠l)
    (eq : (((a.s+j).factorial:ℕ):ZMod p)/(a.s+i).factorial=
      (((b.s+l).factorial:ℕ):ZMod p)/(b.s+k).factorial) : a=b ∧ i=k ∧ j=l := by
  apply ordered_recover ne ne'
  apply Label.exact_of_large prime hv q h large (a.ordered_fits qa ia ja) (b.ordered_fits qb kb lb)
  rwa [a.ordered_value (by omega) (by omega),b.ordered_value (by omega) (by omega)]

#print axioms ordered_value
#print axioms ordered_recover
#print axioms exact_quotient_recovery
end Erdos478.AnchorQuotients.Anchor
