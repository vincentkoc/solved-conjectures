import Green17ParityComponents

/-! # Boolean-grid certificates for both translated endpoints of one polynomial fibre -/

namespace Green17ScalarFibreDirections

open Finset MvPolynomial Green17TranslatedPolynomials Green17ParityComponents

variable {ι : Type*}

noncomputable def gate (q : MvPolynomial ι (ZMod 3)) : MvPolynomial ι (ZMod 3) :=
  C 1+C (-1)*q^2

theorem gate_degree (q : MvPolynomial ι (ZMod 3)) : (gate q).totalDegree ≤ 2*q.totalDegree := by
  apply (totalDegree_add ..).trans
  apply max_le (by simp)
  exact (totalDegree_mul ..).trans (by simpa using totalDegree_pow q 2)

theorem gate_eval (q : MvPolynomial ι (ZMod 3)) (d : ι → ZMod 3) :
    eval d (gate q) = if eval d q=0 then 1 else 0 := by
  have field (t : ZMod 3) : 1+(-1)*t^2 = if t=0 then 1 else 0 := by decide +revert
  simpa [gate] using field (eval d q)

noncomputable def test (p : MvPolynomial ι (ZMod 3)) (x : ι → ZMod 3) (k : ℕ) :=
  gate (part (centered x p) (parity k)) * gate (part (centered x p) (!(parity k)))

theorem test_degree {p : MvPolynomial ι (ZMod 3)} {k : ℕ} (hd : p.totalDegree ≤ k) (x : ι → ZMod 3) :
    (test p x k).totalDegree ≤ 4*k-2 := by
  have a := ((degree_le (centered x p) (parity k)).trans (centered_degree x p)).trans hd
  have b := other_degree ((centered_degree x p).trans hd)
  refine (totalDegree_mul ..).trans ((Nat.add_le_add (gate_degree _) (gate_degree _)).trans ?_)
  change 2*(part (centered x p) (parity k)).totalDegree+2*(part (centered x p) (!(parity k))).totalDegree ≤ _
  omega

theorem test_origin (p : MvPolynomial ι (ZMod 3)) (x : ι → ZMod 3) (k : ℕ) :
    eval 0 (test p x k)=1 := by
  have h : eval 0 (centered x p)=0 := by rw [centered_eval,add_zero,sub_self]
  simp only [test,map_mul,gate_eval,at_origin h,ite_true,one_mul]

theorem same_fibre {p : MvPolynomial ι (ZMod 3)} {x d : ι → ZMod 3} {k : ℕ}
    (h : eval d (test p x k) ≠ 0) :
    eval (x+d) p=eval x p ∧ eval (x+(-d)) p=eval x p := by
  let q := centered x p
  let e := parity k
  have both : eval d (part q e)=0 ∧ eval d (part q (!e))=0 := by
    change eval d (gate (part q e)*gate (part q (!e))) ≠ 0 at h
    rw [map_mul,gate_eval,gate_eval] at h
    by_cases a : eval d (part q e)=0 <;> by_cases b : eval d (part q (!e))=0 <;> simp_all
  have a := congrArg (eval d) (split q e)
  have b := congrArg (eval (-d)) (split q e)
  simp only [map_add,both.1,both.2,add_zero] at a
  simp only [map_add,Green17ParityComponents.eval_neg,both.1,both.2,mul_zero,add_zero] at b
  exact ⟨sub_eq_zero.mp ((centered_eval x d p).symm.trans a.symm),
    sub_eq_zero.mp ((centered_eval x (-d) p).symm.trans b.symm)⟩

end Green17ScalarFibreDirections

#print axioms Green17ScalarFibreDirections.gate
#print axioms Green17ScalarFibreDirections.gate_degree
#print axioms Green17ScalarFibreDirections.gate_eval
#print axioms Green17ScalarFibreDirections.test
#print axioms Green17ScalarFibreDirections.test_degree
#print axioms Green17ScalarFibreDirections.test_origin
#print axioms Green17ScalarFibreDirections.same_fibre
