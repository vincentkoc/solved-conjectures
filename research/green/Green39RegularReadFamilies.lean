import Green39TwoPointHolder
import Green39WeightedSubsetAverage

/-! # A finite regular case of Finner's inequality for independent binary inputs -/

open Finset Real Green39TwoPointHolder Green39WeightedSubsetAverage

namespace Green39RegularReadFamilies

private theorem mix_full {J : Type*} [Fintype J] [DecidableEq J] (D : Finset J)
    (x y : J → ℝ) {p q w : ℝ} (pp : 0<p) (qp : 0<q) (pq : p+q=1)
    (wp : 0<w) (norm : (D.card:ℝ)*w=1) (hx : ∀ j,0≤x j) (hy : ∀ j,0≤y j)
    (out : ∀ j∉D, x j=y j) :
    p*(∏ j, (x j)^w)+q*(∏ j, (y j)^w) ≤ ∏ j, (p*x j+q*y j)^w := by
  let C := ∏ j∈Dᶜ, (x j)^w
  have ec : (∏ j∈Dᶜ, (y j)^w)=C := by
    apply prod_congr rfl
    intro j hj
    rw [out j (mem_compl.mp hj)]
  have mc : (∏ j∈Dᶜ, (p*x j+q*y j)^w)=C := by
    apply prod_congr rfl
    intro j hj
    rw [←out j (mem_compl.mp hj),←add_mul,pq,one_mul]
  have pos : 0≤C := prod_nonneg fun j _ => rpow_nonneg (hx j) _
  rw [←prod_mul_prod_compl D (fun j => (x j)^w),←prod_mul_prod_compl D (fun j => (y j)^w),
    ←prod_mul_prod_compl D (fun j => (p*x j+q*y j)^w),ec,mc]
  change p*((∏ j∈D, (x j)^w)*C)+q*((∏ j∈D, (y j)^w)*C) ≤ _
  rw [←mul_assoc,←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right (mix D x y wp norm pp qp (fun i _ => hx i) (fun i _ => hy i)) pos

theorem product_bound {X J : Type*} [DecidableEq X] [Fintype J] [DecidableEq J]
    (D : X → Finset J) {p q w : ℝ} (pp : 0<p) (qp : 0<q) (pq : p+q=1)
    (wp : 0<w) (norm : ∀ x, ((D x).card:ℝ)*w=1) (S : Finset X)
    (F : J → Finset X → ℝ) (pos : ∀ j A, 0≤F j A)
    (reads : ∀ x j, j∉D x → ∀ A, F j (insert x A)=F j A) :
    avg p q S (fun A => ∏ j, (F j A)^w) ≤ ∏ j, (avg p q S (F j))^w := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp
  | @insert x S out ih =>
    let K := fun j A => q*F j A+p*F j (insert x A)
    have kp : ∀ j A, 0≤K j A := fun j A => add_nonneg (mul_nonneg qp.le (pos j A)) (mul_nonneg pp.le (pos j _))
    have kr : ∀ y j, j∉D y → ∀ A, K j (insert y A)=K j A := by
      intro y j hy A
      dsimp [K]
      rw [reads y j hy A,insert_comm x y,reads y j hy]
    rw [avg_insert p q out]
    calc
      _ ≤ avg p q S (fun A => ∏ j, (K j A)^w) := by
        apply avg_mono pp.le qp.le S
        intro A _
        exact mix_full (D x) (fun j => F j A) (fun j => F j (insert x A))
          qp pp (by linarith only [pq]) wp (norm x) (fun j => pos j A) (fun j => pos j _) (fun j hj => (reads x j hj A).symm)
      _ ≤ ∏ j, (avg p q S (K j))^w := ih K kp kr
      _ = _ := by simp only [avg_insert p q out,K]

#print axioms product_bound

end Green39RegularReadFamilies
