import CunninghamPrimeProductModel

/-! Expectations of coordinate products on a finite product space.
Off-diagonal terms of a sum of centered coordinates have mean zero. -/
namespace CunninghamChain.OrbitMoments
open Finset
open scoped Classical
noncomputable section
variable {Q R : Type*} {A : Q→Type*} [Fintype Q] [∀ q,Fintype (A q)] [CommSemiring R]

theorem average_sum {ι : Type*} (I : Finset ι) (w : (q : Q)→A q→R) (f : ι→((q : Q)→A q)→R) :
    productAverage w (fun ω => ∑ i∈I,f i ω)=∑ i∈I,productAverage w (f i) := by
  simp only [productAverage,mul_sum]
  rw [sum_comm]

theorem average_subset (w g : (q : Q)→A q→R) (one : ∀ q,∑ a,w q a=1) (T : Finset Q) :
    productAverage w (fun ω => ∏ q∈T,g q (ω q)) = ∏ q∈T,∑ a,w q a*g q a := by
  let h (q : Q) (a : A q) := if q∈T then g q a else 1
  have eq (ω : (q : Q)→A q) : (∏ q,h q (ω q))=∏ q∈T,g q (ω q) := by simp [h,prod_ite_mem]
  rw [←show (fun ω : (q : Q)→A q => ∏ q,h q (ω q))=(fun ω => ∏ q∈T,g q (ω q)) from funext eq,
    average_product]
  have factor (q : Q) : (∑ a,w q a*h q a)=if q∈T then ∑ a,w q a*g q a else 1 := by
    by_cases mem : q∈T <;> simp [h,mem,one]
  simp_rw [factor]
  simp

theorem average_square (w g : (q : Q)→A q→R) (one : ∀ q,∑ a,w q a=1)
    (zero : ∀ q,∑ a,w q a*g q a=0) :
    productAverage w (fun ω => (∑ q,g q (ω q))^2) = ∑ q,∑ a,w q a*(g q a)^2 := by
  have pair (q r : Q) : productAverage w (fun ω => g q (ω q)*g r (ω r)) =
      if q=r then ∑ a,w q a*(g q a)^2 else 0 := by
    by_cases eq : q=r
    · subst r
      rw [if_pos rfl]
      simpa only [prod_singleton,pow_two] using average_subset w (fun q a => g q a*g q a) one {q}
    · simpa [eq,zero] using average_subset w g one {q,r}
  simp_rw [pow_two,Fintype.sum_mul_sum]
  rw [average_sum]
  apply sum_congr rfl
  intro q _
  rw [average_sum]
  simp_rw [pair]
  simp [pow_two]

#print axioms average_square
end
end CunninghamChain.OrbitMoments
