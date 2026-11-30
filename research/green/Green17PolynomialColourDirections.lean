import Green17FiniteDensityTransfer
import Green17ScalarFibreDirections

/-! # Restricted progressions in unions of polynomial level sets -/

namespace Green17PolynomialColourDirections

open Finset Filter MvPolynomial Green17 Green17OrderedDirectionCount Green17PointwisePolynomialCertificates
open Green17ScalarFibreDirections

variable {n : ℕ} {J : Type*} [Fintype J]

def ByColours (A : Finset (Fin n → ZMod 3)) (p : J → MvPolynomial (Fin n) (ZMod 3)) : Prop :=
  ∀ x ∈ A, ∀ y, (∀ j, eval y (p j)=eval x (p j)) → y ∈ A

def cost (k : J → ℕ) := ∑ j, (4*k j-2)

theorem twice (d : Fin n → ZMod 3) : 2 • d = -d := by
  have hh : ∀ t : ZMod 3, 2 • t = -t := by decide
  funext i
  exact hh (d i)

theorem certificate {A : Finset (Fin n → ZMod 3)} (p : J → MvPolynomial (Fin n) (ZMod 3))
    (k : J → ℕ) (deg : ∀ j, (p j).totalDegree ≤ k j) (cl : ByColours A p) :
    Certified A (cost k) := by
  classical
  intro x hx
  refine ⟨∏ j, test (p j) x (k j),?_,?_,?_⟩
  · exact (totalDegree_finsetProd ..).trans (sum_le_sum (fun j _ => test_degree (deg j) x))
  · simp only [map_prod,test_origin,prod_const_one,ne_eq,one_ne_zero,not_false_eq_true]
  · intro b hb
    rw [map_prod] at hb
    have hh (j : J) := same_fibre ((prod_ne_zero_iff.mp hb) j (mem_univ j))
    refine mem_filter.mpr ⟨mem_univ _,cl x hx _ (fun j => (hh j).1),?_⟩
    rw [twice]
    exact cl x hx _ fun j => (hh j).2

theorem coloured_count {A : Finset (Fin n → ZMod 3)} (p : J → MvPolynomial (Fin n) (ZMod 3))
    (k : J → ℕ) (deg : ∀ j, (p j).totalDegree ≤ k j) (cl : ByColours A p) :
    A.card*2^n ≤ (numRestrictedAPs A+A.card)*2^(cost k) := global (certificate p k deg cl)

theorem affine_count {r : ℕ} {A : Finset (Fin n → ZMod 3)} (p : Fin r → MvPolynomial (Fin n) (ZMod 3))
    (deg : ∀ j, (p j).totalDegree ≤ 1) (cl : ByColours A p) :
    A.card*2^n ≤ (numRestrictedAPs A+A.card)*2^(2*r) := by
  have h := coloured_count p (fun _ => 1) deg cl
  simpa [cost,Nat.mul_comm] using h

theorem positive (k : J → ℕ) {α : ℝ} (ha : 0<α) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Finset (Fin n → ZMod 3),
      ∀ p : J → MvPolynomial (Fin n) (ZMod 3), (∀ j, (p j).totalDegree ≤ k j) →
      ByColours A p → α*3^n ≤ (A.card:ℝ) → c*6^n ≤ (numRestrictedAPs A:ℝ) := by
  obtain ⟨c,hc,hh⟩ := Green17FiniteDensityTransfer.positive (cost k) ha
  refine ⟨c,hc,?_⟩
  filter_upwards [hh] with n hn
  intro A p hp hA
  exact hn A (certificate p k hp hA)

end Green17PolynomialColourDirections

#print axioms Green17PolynomialColourDirections.ByColours
#print axioms Green17PolynomialColourDirections.cost
#print axioms Green17PolynomialColourDirections.twice
#print axioms Green17PolynomialColourDirections.certificate
#print axioms Green17PolynomialColourDirections.coloured_count
#print axioms Green17PolynomialColourDirections.affine_count
#print axioms Green17PolynomialColourDirections.positive
