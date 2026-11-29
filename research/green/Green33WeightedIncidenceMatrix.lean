import Green33AsymmetricFibers
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Weighted row intersections of an incidence matrix. Distinct rows
are controlled by the ordinary difference profile of the label set. -/
namespace Green33QuadraticDeficit
open Finset Green33TailEnergy
open scoped Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def incidence (D:Finset G) (x z:G):ℝ:=if z-x∈D then 1 else 0

def distinctInputs (D X:Finset G) (z:G):ℕ:=(X.filter (fun x=>z-x∈D)).card

omit [Fintype G] in
private theorem intersection (D X:Finset G) (z w:G):
    (X.filter (fun x=>z-x∈D ∧ w-x∈D)).card≤diffReps D (z-w):=by
  apply card_le_card_of_injOn (f:=fun x=>(z-x,w-x))
  · intro x hx
    obtain ⟨a,b⟩:=(mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,by change (z-x)-(w-x)=z-w;abel⟩
  · intro x _ y _ h
    exact sub_right_inj.mp (congrArg Prod.fst h : z-x=z-y)

theorem incidence_energy (D X:Finset G) (a err:G→ℝ) (P M:ℝ) (an:∀ z,0≤a z) (en:∀ z,0≤err z)
    (peak:∀ z,(distinctInputs D X z:ℝ)≤P) (cap:∀ z,a z≤M)
    (roof:∀ t:G,t≠0 → (diffReps D t:ℝ)≤2+err t):
    let A:=∑ z:G,a z
    (∑ x∈X,(∑ z:G,a z*incidence D x z)^2) ≤ P*(∑ z:G,(a z)^2)+2*A^2+M*A*(∑ t:G,err t) := by
  let L:=incidence D
  let row (z w:G):=∑ x∈X,L x z*L x w
  let A:=∑ z:G,a z
  have rc (z w:G):row z w=((X.filter (fun x=>z-x∈D ∧ w-x∈D)).card:ℝ):=by
    rw [card_filter];push_cast
    apply sum_congr rfl;intro x _
    by_cases h:z-x∈D <;> by_cases b:w-x∈D <;> simp [L,incidence,h,b]
  have rb (z w:G):row z w≤(if w=z then P else 0)+2+err (z-w):=by
    rw [rc]
    by_cases e:w=z
    · subst w;simp only [and_self,if_true,sub_self]
      exact le_trans (peak z) (by linarith only [en 0])
    · rw [if_neg e,zero_add]
      exact (Nat.cast_le.mpr (intersection D X z w)).trans (roof _ (sub_ne_zero.mpr (Ne.symm e)))
  have identity:(∑ x∈X,(∑ z:G,a z*L x z)^2)=∑ z:G,∑ w:G,a z*a w*row z w:=by
    simp only [pow_two,sum_mul,mul_sum,row]
    rw [sum_comm]
    apply sum_congr rfl;intro z _
    rw [sum_comm]
    apply sum_congr rfl;intro w _
    exact sum_congr rfl (fun x _=>by ring)
  have es (z:G):(∑ w:G,err (z-w))=∑ t:G,err t:=by
    let perm:G≃G:={toFun:=fun w=>z-w,invFun:=fun w=>z-w,left_inv:=by intro w;exact sub_sub_cancel z w,right_inv:=by intro w;exact sub_sub_cancel z w}
    exact Fintype.sum_equiv perm _ _ (fun _=>rfl)
  have one (z w:G):a z*a w*row z w≤(if w=z then P*(a z)^2 else 0)+2*a z*a w+
      M*a z*err (z-w):=by
    have raw:=mul_le_mul_of_nonneg_left (rb z w) (mul_nonneg (an z) (an w))
    have weight:=mul_le_mul_of_nonneg_right (cap w) (mul_nonneg (an z) (en (z-w)))
    by_cases e:w=z
    · subst w;simp only [if_true] at raw ⊢;nlinarith only [raw,weight]
    · simp only [if_neg e,zero_add] at raw ⊢;nlinarith only [raw,weight]
  have rowbd (z:G):(∑ w:G,a z*a w*row z w)≤P*(a z)^2+2*a z*A+M*a z*(∑ t:G,err t):=by
    simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,←mul_sum,es,A] using sum_le_sum (s:=univ) (fun w _=>one z w)
  change (∑ x∈X,(∑ z:G,a z*L x z)^2)≤_
  rw [identity]
  apply (sum_le_sum (s:=univ) (fun z _=>rowbd z)).trans_eq
  simp only [sum_add_distrib,←sum_mul,←mul_sum,A];ring

#print axioms incidence_energy
end Green33QuadraticDeficit
