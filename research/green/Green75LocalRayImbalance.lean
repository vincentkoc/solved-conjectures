import Green75AffineSlopeCoordinates
import Green75PencilSignCrossing

/-! A line of small imbalance relative to its ray bias through each prescribed pivot. -/
noncomputable section
namespace Green75LocalRayImbalance
open Finset Green75AffineSlopeCoordinates

def linePoints (X : Finset Point) (a : ℝ) (L : ℝ × ℝ) : Finset Point :=
  X.filter fun x => x.2 = L.1 * abscissa a x + L.2

def rayBias (X : Finset Point) (a : ℝ) (L : ℝ × ℝ) (p : Point) : ℤ :=
  ∑ x ∈ linePoints X a L, sgn (abscissa a x - abscissa a p)

theorem pivot_lies (a : ℝ) (p : Point) (t : ℝ) : lies a (lineThrough a p t) p := by
  unfold lies lineThrough
  dsimp
  ring

theorem score_by_rows {ι : Type*} (A : Finset ι) (f : ι → ℝ) (v : ι → ℤ) (t : ℝ) :
    ∑ x ∈ A, v x * sgn (f x - t) =
      ∑ y ∈ A.image f, ((∑ x ∈ A, if f x = y then v x else 0) * sgn (y-t)) := by
  classical
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have mem : f x ∈ A.image f := mem_image_of_mem _ hx
  simp [ite_mul,mem]

theorem local_balance (X : Finset Point) (a : ℝ) (inj : Set.InjOn (abscissa a) (X : Set Point))
    {p : Point} (hp : p ∈ X) (hn : 2 ≤ X.card) :
    ∃ q ∈ X, p ≠ q ∧
      Green75.imbalance X p q ≤ |rayBias X a (lineThrough a p (slope a p q)) p| := by
  classical
  let A := X.erase p
  let f := slope a p
  let v := fun x => sgn (abscissa a x-abscissa a p)
  let T := A.image f
  let w := fun y : ℝ => ∑ x ∈ A, if f x = y then v x else 0
  have hA : A.Nonempty := by
    apply Finset.card_pos.mp
    dsimp [A]
    rw [Finset.card_erase_of_mem hp]
    omega
  have ne (x : Point) (hx : x ∈ A) : abscissa a x ≠ abscissa a p :=
    fun eqn => (mem_erase.mp hx).1 (inj (mem_erase.mp hx).2 hp eqn)
  obtain ⟨t,ht,h⟩ := Green75PencilSignCrossing.ordered_crossing T (hA.image f) w
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
  have row : ∑ x ∈ A, v x * sgn (f x - f q) =
      ∑ y ∈ T, (if f q < y then w y else if y < f q then -w y else 0) := by
    rw [score_by_rows]
    apply sum_congr rfl
    intro y _
    rw [sgn_difference]
    split_ifs <;> simp [w]
  have sign_sum : ∑ x ∈ X, sgn (Green75.cross p q x) =
      v q * ∑ x ∈ A, v x * sgn (f x - f q) := by
    rw [← sum_erase_add X (fun x => sgn (Green75.cross p q x)) hp]
    simp only [Green75.cross_self_left,sgn,lt_self_iff_false,if_false,add_zero,mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [cross_factor (ne q hq) (ne x hx)]
    change sgn (_ * _ * _) = _
    rw [sgn_product,sgn_product,mul_assoc]
    rfl
  have bias : rayBias X a (lineThrough a p (f q)) p = w (f q) := by
    unfold rayBias linePoints
    rw [sum_filter,← sum_erase_add X _ hp]
    have zeroAt : sgn (abscissa a p-abscissa a p)=0 := by simp [sgn]
    simp only [zeroAt,ite_self,add_zero]
    apply sum_congr rfl
    intro x hx
    exact if_congr ((slope_lies (ne x hx) (f q)).symm) rfl rfl
  refine ⟨q,(mem_erase.mp hq).2,(mem_erase.mp hq).1.symm,?_⟩
  rw [imbalance_sum,sign_sum,abs_mul,show |v q|=1 from abs_sgn (sub_ne_zero.mpr (ne q hq)),
    one_mul,row,bias]
  exact h

theorem unique_line {a : ℝ} {p q L M : Point} (h : abscissa a p ≠ abscissa a q)
    (lp : lies a L p) (lq : lies a L q) (mp : lies a M p) (mq : lies a M q) : L=M := by
  unfold lies at *
  have zero : (L.1-M.1)*(abscissa a p-abscissa a q)=0 := by linarith
  have eqn : L.1=M.1 := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (sub_ne_zero.mpr h))
  exact Prod.ext eqn (by rw [eqn] at lp; linarith)

#print axioms Green75LocalRayImbalance.linePoints
#print axioms Green75LocalRayImbalance.rayBias
#print axioms Green75LocalRayImbalance.pivot_lies
#print axioms Green75LocalRayImbalance.score_by_rows
#print axioms Green75LocalRayImbalance.local_balance
#print axioms Green75LocalRayImbalance.unique_line
end Green75LocalRayImbalance
