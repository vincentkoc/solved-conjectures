import Mathlib

/-! Exact tensor-product averages for independently sampled labels. The
local law may vary with the prime and may include a neutral label. -/
namespace CunninghamChain.OrbitMoments
open Finset
open scoped Classical
noncomputable section

def productAverage {Q R : Type*} {A : Q→Type*} [Fintype Q] [∀ q,Fintype (A q)] [CommSemiring R]
    (w : (q : Q)→A q→R) (F : ((q : Q)→A q)→R) : R := ∑ ω,(∏ q,w q (ω q))*F ω

theorem average_product {Q R : Type*} {A : Q→Type*} [Fintype Q] [∀ q,Fintype (A q)] [CommSemiring R]
    (w g : (q : Q)→A q→R) :
    productAverage w (fun ω => ∏ q,g q (ω q))=∏ q,∑ a,w q a*g q a := by
  simpa only [productAverage,←prod_mul_distrib] using (Fintype.prod_sum (fun q a => w q a*g q a)).symm

/-- Observations at a repeated coordinate all see the same local label. -/
theorem average_tuple {Q R : Type*} {A : Q→Type*} [Fintype Q] [∀ q,Fintype (A q)] [CommSemiring R] [DecidableEq Q]
    {k : ℕ} (w : (q : Q)→A q→R) (u : Fin k→Q) (g : Fin k→(q : Q)→A q→R) :
    productAverage w (fun ω => ∏ i,g i (u i) (ω (u i))) =
      ∏ q,∑ a,w q a * ∏ i∈univ.filter (fun i => u i=q),g i q a := by
  let h (q : Q) (a : A q) := ∏ i∈univ.filter (fun i => u i=q),g i q a
  have grouped (ω : (q : Q)→A q) : (∏ i,g i (u i) (ω (u i))) = ∏ q,h q (ω q) := by
    rw [←prod_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=u) (fun _ _ => mem_univ _) (fun i => g i (u i) (ω (u i)))]
    apply prod_congr rfl
    intro q _
    apply prod_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  simp_rw [grouped]
  exact average_product w h

#print axioms average_product
#print axioms average_tuple
end
end CunninghamChain.OrbitMoments
