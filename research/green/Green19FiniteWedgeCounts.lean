import Green19TripartiteHoleClosure

/-! Exact pointwise inclusion–exclusion for triangles and their complements. -/

open Finset Green19TripartiteHoleClosure
namespace Green19FiniteWedgeCounts

noncomputable def bit (p : Prop) : ℤ := by classical exact if p then 1 else 0

theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by classical simp [bit]; split <;> decide

theorem bit_eq_zero {p : Prop} : bit p=0 ↔ ¬p := by classical by_cases h : p <;> simp [bit,h]

def openWedge (p q r : Prop) : Prop :=
  (p ∧ q ∧ ¬r) ∨ (p ∧ r ∧ ¬q) ∨ (q ∧ r ∧ ¬p)

theorem local_count (p q r : Prop) :
    3*bit (¬p ∧ ¬q ∧ ¬r) + 3*(bit p+bit q+bit r) =
      3 + 2*(bit p*bit q+bit p*bit r+bit q*bit r) + bit (openWedge p q r) := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> norm_num [hp,hq,hr,bit,openWedge]

theorem wedge_iff (p q r : Prop) :
    ¬openWedge p q r ↔ (p → q → r) ∧ (p → r → q) ∧ (q → r → p) := by
  unfold openWedge
  tauto

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def triple (F : G → G → G → ℤ) : ℤ := ∑ x, ∑ y, ∑ z, F x y z

noncomputable def bad (B : G → G → Prop) : ℤ :=
  triple (fun x y z => bit (openWedge (B x y) (rowEdge B x z) (colEdge B y z)))

theorem bad_nonneg (B : G → G → Prop) : 0 ≤ bad B :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => bit_nonneg _)))

theorem bad_zero_iff (B : G → G → Prop) : bad B=0 ↔ Closed B := by
  classical
  let w (x y z : G) := bit (openWedge (B x y) (rowEdge B x z) (colEdge B y z))
  have hn (x y z : G) : 0 ≤ w x y z := bit_nonneg _
  have hy (x y : G) : 0 ≤ ∑ z, w x y z := sum_nonneg fun _ _ => bit_nonneg _
  have hx (x : G) : 0 ≤ ∑ y, ∑ z, w x y z := sum_nonneg fun y _ => hy x y
  change (∑ x, ∑ y, ∑ z, w x y z)=0 ↔ _
  simp only [sum_eq_zero_iff_of_nonneg (fun x _ => hx x),sum_eq_zero_iff_of_nonneg (fun y _ => hy _ y),
    sum_eq_zero_iff_of_nonneg (fun z _ => hn _ _ z),mem_univ,forall_true_left]
  simp only [w,bit_eq_zero,wedge_iff,Closed]

end Green19FiniteWedgeCounts
