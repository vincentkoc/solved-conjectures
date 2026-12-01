import CunninghamJonesCriticalDiscriminantProduct

/-! A nonempty bank of shifted discriminants has a private simple zero.
Its leading coefficient is a common factor to the bank size times a rational square. -/
namespace CunninghamChain.JonesDiscriminantRank
open Polynomial Finset JonesMonodromy
open scoped Classical
noncomputable section

def discBank (n : ℕ) (A : Finset ℕ) := ∏ k ∈ A,parameterDisc n k
def commonLeading (n : ℕ) := discScalar n*(2/3:ℚ)^(n-1)
def shiftScale (n k : ℕ) := ((2:ℚ)^k)^(n-1)

theorem mapped_bank {n : ℕ} (hn : 1<n) (A : Finset ℕ) :
    (discBank n A).map (algebraMap ℚ ℂ)=C ((discScalar n:ℂ)^A.card)*
      branchProduct (geom ℂ n) (3:ℂ)⁻¹ (-(2/3:ℂ)) A := by
  simp only [discBank,Polynomial.map_prod,disc_factorization hn,Finset.prod_mul_distrib,
    Finset.prod_const,branchProduct,Finset.prod_product, map_pow]

theorem bank_not_square {n : ℕ} (hn : 1<n) {A : Finset ℕ} (ne : A.Nonempty) (q : ℚ[X]) :
    discBank n A≠q^2 := by
  intro eq
  have nd : (n:ℂ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have ns : (n:ℂ)+1≠0 := by exact_mod_cast (show n+1≠0 by omega)
  have reg := zeroFibre_separable (K:=ℂ) (show 0<n by omega)
  obtain ⟨u,root,der⟩ := private_zero (p:=geom ℂ n) ne ((geom_shape n).2.trans_gt hn)
    (by norm_num : -(2/3:ℂ)≠0) reg (fun _ _ a b e => critical_values_injective nd ns a b e)
  let g := branchProduct (geom ℂ n) (3:ℂ)⁻¹ (-(2/3:ℂ)) A
  let z := (discScalar n:ℂ)^A.card
  let Q := q.map (algebraMap ℚ ℂ)
  have nz : z≠0 := by
    apply pow_ne_zero
    simp only [discScalar,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,Rat.cast_natCast]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero n nd)
  have id : C z*g=Q^2 := by
    rw [←mapped_bank hn,eq,Polynomial.map_pow]
  have zero : Q.eval u=0 := by
    have e := congrArg (eval u) id
    rw [eval_mul,show g.eval u=0 from root,mul_zero,eval_pow] at e
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp e.symm
  have e := congrArg (fun f : ℂ[X] => f.derivative.eval u) id
  change (C z*g).derivative.eval u=(Q^2).derivative.eval u at e
  rw [derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C,derivative_pow] at e
  simp only [show 2-1=1 by decide,pow_one,eval_mul,zero,mul_zero,zero_mul] at e
  exact (mul_ne_zero nz der) e

theorem bank_shape {n : ℕ} (hn : 1<n) (A : Finset ℕ) :
    (discBank n A).natDegree=(n-1)*A.card ∧
      (discBank n A).leadingCoeff=commonLeading n^A.card*(∏ k ∈ A,shiftScale n k)^2 := by
  have deg (k : ℕ) := (parameter_shape hn k).1
  have nz (k : ℕ) : parameterDisc n k≠0 :=
    ne_zero_of_natDegree_gt (show 0<(parameterDisc n k).natDegree by rw [deg];omega)
  have lc (k : ℕ) : (parameterDisc n k).leadingCoeff=commonLeading n*(shiftScale n k)^2 := by
    have four : (4:ℚ)^k=((2:ℚ)^k)^2 := by
      rw [show (4:ℚ)=2^2 by norm_num,←pow_mul,←pow_mul,Nat.mul_comm]
    rw [(parameter_shape hn k).2,commonLeading,shiftScale,mul_pow,four,pow_right_comm ((2:ℚ)^k) 2 (n-1)]
    ring
  constructor
  · rw [discBank,natDegree_prod _ _ (fun k _ => nz k)]
    simp [deg,mul_comm]
  · simp only [discBank,leadingCoeff_prod,lc,Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow]

#print axioms bank_not_square
#print axioms bank_shape
end
end CunninghamChain.JonesDiscriminantRank
