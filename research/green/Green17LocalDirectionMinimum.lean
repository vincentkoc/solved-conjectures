import Green17SharpDegreeCost

/-! # Sharp local count in every dimension and at every polynomial degree -/

namespace Green17LocalDirectionMinimum

open Finset MvPolynomial Green17OrderedDirectionCount Green17SharpDegreeCost
open Green17PointwisePolynomialCertificates

theorem cardinal_bound {n H : ℕ} {A : Finset (Fin n → ZMod 3)} {x} (hx : x ∈ A)
    (h : 2^n ≤ (good A x).card*2^H) : 2^(n-H) ≤ (good A x).card := by
  by_cases hn : H ≤ n
  · apply Nat.le_of_mul_le_mul_right (c:=2^H) _ (by positivity)
    simpa only [←pow_add,Nat.sub_add_cancel hn] using h
  · rw [Nat.sub_eq_zero_of_le (by omega),pow_zero]
    exact card_pos.mpr ⟨_,zero_good hx⟩

theorem large (k t : ℕ) : ∃ p : MvPolynomial (Fin (4*(k+1)-2+t)) (ZMod 3),
    p.totalDegree ≤ k+1 ∧ eval 0 p=0 ∧ (good (level p) 0).card=2^t := by
  rw [show 4*(k+1)-2+t=(k+1+k)+(k+1+k)+t by omega]
  exact witness k t

theorem at_budget (d : ℕ) : ∃ p : MvPolynomial (Fin (4*d-2)) (ZMod 3),
    p.totalDegree ≤ d ∧ eval 0 p=0 ∧ (good (level p) 0).card=1 := by
  cases d with
  | zero =>
    refine ⟨0,by simp,by simp,?_⟩
    have whole {n : ℕ} : good (level (0 : MvPolynomial (Fin n) (ZMod 3))) 0=univ := by
      ext b
      simp only [good,level,mem_filter,mem_univ,map_zero,true_and]
    rw [whole,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    rfl
  | succ k => simpa using large k 0

end Green17LocalDirectionMinimum

#print axioms Green17LocalDirectionMinimum.cardinal_bound
#print axioms Green17LocalDirectionMinimum.large
#print axioms Green17LocalDirectionMinimum.at_budget
