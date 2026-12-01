import CunninghamJonesCyclicPolynomial

/-! Subtracting the all-ones vector turns the reflected polynomial into an integral
cyclic sequence with scalar autocorrelation. -/
namespace CunninghamChain.CyclicJones
open AddMonoidAlgebra

noncomputable def ones (N : ℕ) [NeZero N] : Cyc ℤ N :=
  .ofCoeff (Finsupp.equivFunOnFinite.symm (fun _ => 1))

@[simp] theorem ones_coeff {N : ℕ} [NeZero N] (i : ZMod N) : (ones N).coeff i=1 := rfl

theorem adj_ones {N : ℕ} [NeZero N] : scale (-1) (ones N)=ones N := by
  ext i;simp [adj_coeff]

theorem mul_ones {N : ℕ} [NeZero N] (h : Cyc ℤ N) :
    h*ones N=((∑ i : ZMod N, h.coeff i : ℤ) : Cyc ℤ N)*ones N := by
  classical
  induction h using AddMonoidAlgebra.induction with
  | zero => simp
  | single_add j c h _ _ ih =>
    simp only [add_mul,ih,coeff_add,Finsupp.add_apply,Finset.sum_add_distrib,Int.cast_add]
    congr 1
    simp [Finsupp.single_apply]
    ext i
    rw [←zsmul_eq_mul]
    change (single j c * ones N).coeff i = c*(ones N).coeff i
    simp

theorem mass_centered {N : ℕ} [NeZero N] (g : Cyc ℤ N) (m : ℤ)
    (sum : ∑ i, g.coeff i=m+N)
    (mass : g*scale (-1) g=((m : Cyc ℤ N)+ones N)*scale (-1) ((m : Cyc ℤ N)+ones N)) :
    (g-ones N)*scale (-1) (g-ones N)=(m: Cyc ℤ N)^2 := by
  have a := mul_ones g
  rw [sum,Int.cast_add,Int.cast_natCast] at a
  have b : scale (-1) g*ones N=((m: Cyc ℤ N)+N)*ones N := by
    simpa [adj_ones] using congrArg (scale (-1 : ZMod N)) a
  have c := mul_ones (ones N)
  simp [ZMod.card] at c
  rw [map_sub,adj_ones,sub_mul,mul_sub,mul_sub,mass,
    map_add,map_intCast,adj_ones,a,mul_comm (ones N) (scale (-1) g),b]
  linear_combination 2*c

#print axioms mul_ones
#print axioms mass_centered
end CunninghamChain.CyclicJones
