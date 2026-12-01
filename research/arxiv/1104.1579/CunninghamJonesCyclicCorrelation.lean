import CunninghamJonesCyclicFrobenius

/-! Integral cyclic correlations, augmentation and their norm-one equality case. -/
namespace CunninghamChain.CyclicJones
open AddMonoidAlgebra

theorem scale_comp {R : Type*} [CommRing R] {N : ℕ} (a b : ZMod N) (v : Cyc R N) :
    scale a (scale b v)=scale (a*b) v := by
  induction v using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add i c v _ _ ih => simp [ih,mul_assoc]

theorem adj_coeff {N : ℕ} (v : Cyc ℤ N) (i : ZMod N) :
    (scale (-1) v).coeff i=v.coeff (-i) := by
  classical
  induction v using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add j c v _ _ ih =>
    simp [ih,Finsupp.single_apply, neg_eq_iff_eq_neg]

theorem dot_zero {N : ℕ} [NeZero N] (u v : Cyc ℤ N) :
    (u*scale (-1) v).coeff 0=∑ i : ZMod N, u.coeff i * v.coeff i := by
  classical
  induction u using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add j c u _ _ ih =>
    simp [add_mul,ih,adj_coeff,Finsupp.single_apply,Finset.sum_add_distrib,
      ite_mul]

theorem weight_one {N : ℕ} [NeZero N] (v : Cyc ℤ N) (h : v*scale (-1) v=1) :
    ∃ i : ZMod N, ∃ s : ℤ, s^2=1 ∧ v=single i s := by
  classical
  have w := congrArg (fun x : Cyc ℤ N => x.coeff 0) h
  rw [dot_zero] at w
  have mass : ∑ i : ZMod N, (v.coeff i)^2=1 := by simpa [pow_two,one_def] using w
  obtain ⟨i,hi⟩ : ∃ i, v.coeff i≠0 := by
    by_contra! bad
    simp [bad] at mass
  have pos : 1≤(v.coeff i)^2 := by have := sq_pos_of_ne_zero hi;omega
  have bound := Finset.single_le_sum (f:=fun j => (v.coeff j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have one : (v.coeff i)^2=1 := by omega
  refine ⟨i,v.coeff i,one,?_⟩
  ext j
  by_cases eq : i=j
  · subst j;simp
  · have rest := Finset.sum_erase_add (s:=Finset.univ) (f:=fun j => (v.coeff j)^2)
        (Finset.mem_univ i)
    have sub := Finset.single_le_sum (f:=fun j => (v.coeff j)^2) (fun j _ => sq_nonneg _)
      (show j∈Finset.univ.erase i from Finset.mem_erase.mpr ⟨Ne.symm eq,Finset.mem_univ _⟩)
    have z : (v.coeff j)^2=0 := by nlinarith [sq_nonneg (v.coeff j)]
    have vj : v.coeff j=0 := by simpa using z
    simp [eq,vj]

theorem integer_cancel {N : ℕ} {u v : Cyc ℤ N} {a : ℤ} (ha : a≠0)
    (h : (a : Cyc ℤ N)*u=(a : Cyc ℤ N)*v) : u=v := by
  rw [←zsmul_eq_mul,←zsmul_eq_mul] at h
  ext i
  have localEq := congrArg (fun v : Cyc ℤ N => v.coeff i) h
  change a*u.coeff i=a*v.coeff i at localEq
  exact mul_left_cancel₀ ha localEq

#print axioms dot_zero
#print axioms weight_one
end CunninghamChain.CyclicJones
