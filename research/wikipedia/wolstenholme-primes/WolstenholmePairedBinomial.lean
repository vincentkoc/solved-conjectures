import FormalConjecturesUtil

/-! Pair opposite factors in a complete binomial row at an odd modulus. -/
namespace WolstenholmePrime.BinomialRows
open Finset

def row (p a : ℕ) := ((a+1)*p-1).choose (p-1)

theorem paired_product (h a : ℕ) (p : ℕ) (hp : p=2*h+1) :
    (p-1).factorial * row p a =
      ∏ i ∈ range h, ((i+1)*(p-(i+1))+p^2*(a*(a+1))) := by
  have pred : p-1=h+h := by omega
  have arg : (a+1)*p-1=a*p+(p-1) := by rw [Nat.add_mul,one_mul];omega
  unfold row
  rw [arg,← Nat.ascFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_prod_range,pred,
    prod_range_add,← prod_range_reflect (fun j => (a*p+1)+(h+j)) h,← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have ih := mem_range.mp hi
  have sym : h+(h-1-i)+1=p-(i+1) := by omega
  have eq : (i+1)+(p-(i+1))=p := by omega
  let j := p-(i+1)
  have z : (a*p+(i+1))*(a*p+j)=(i+1)*j+p^2*(a*(a+1)) := by
    calc
      _ = (i+1)*j+a*p*((i+1)+j)+(a*p)^2 := by ring
      _ = _ := by rw [show (i+1)+j=p from eq];ring
  rw [show a*p+1+i=a*p+(i+1) by omega,
    show a*p+1+(h+(h-1-i))=a*p+j by dsimp [j];omega]
  exact z

#print axioms WolstenholmePrime.BinomialRows.paired_product

end WolstenholmePrime.BinomialRows
