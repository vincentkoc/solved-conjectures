import CunninghamJonesFactorPerturbation

/-! A uniform nonzero resultant for the limiting Jones trinomial. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial

noncomputable def limitForm (j : ℕ) : ℤ[X] := C 3*X^(j+1)-X-C 2
noncomputable def limitSlope (j : ℕ) : ℤ[X] := C (3*((j:ℤ)+1))*X^j-1
noncomputable def limitDiscriminant (j : ℕ) : ℤ :=
  (limitForm j).resultant (limitSlope j) (j+1) j

private theorem no_double_root (j : ℕ) {z : ℂ}
    (root : 3*z^(j+1)-z-2=0) (critical : 3*((j:ℂ)+1)*z^j-1=0) : False := by
  rw [pow_succ] at root
  have coord : (j:ℂ)*z= -2*((j:ℂ)+1) := by
    linear_combination z*critical - ((j:ℂ)+1)*root
  have pos : (0:ℝ)≤(j:ℝ)+1 := by positivity
  have mul := congrArg norm coord
  have magnitude : (j:ℝ)*‖z‖=2*((j:ℝ)+1) := by
    simpa [norm_mul,←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos] using mul
  have far : 1<‖z‖ := by
    by_contra! small
    nlinarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) j)]
  have cv : 3*((j:ℂ)+1)*z^j=1 := by linear_combination critical
  have abscrit := congrArg norm cv
  have cm : 3*((j:ℝ)+1)*‖z‖^j=1 := by
    simpa [norm_mul,norm_pow,←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_add,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos] using abscrit
  nlinarith [one_le_pow₀ far.le (n:=j),mul_nonneg (Nat.cast_nonneg (α:=ℝ) j)
    (sub_nonneg.mpr (one_le_pow₀ far.le (n:=j)))]

theorem discriminant_ne_zero {j : ℕ} (hj : 0<j) : limitDiscriminant j≠0 := by
  let f := Int.castRingHom ℂ
  let H := (limitForm j).map f
  let S := (limitSlope j).map f
  have heq : H=3*X^(j+1)-X-2 := by simp [H,f,limitForm]
  have seq : S=3*C ((j:ℂ)+1)*X^j-1 := by simp [S,f,limitSlope]
  have hd : H.natDegree=j+1 := by
    rw [heq]
    compute_degree!
    simp [hj.ne']
  have sd : S.natDegree≤j := by rw [seq];compute_degree
  intro zero
  have value := congrArg f zero
  change f ((limitForm j).resultant (limitSlope j) (j+1) j)=f 0 at value
  rw [← resultant_map_map,map_zero] at value
  change H.resultant S (j+1) j=0 at value
  rw [← hd,resultant_eq_prod_eval _ _ _ sd (IsAlgClosed.splits _)] at value
  have hn : H≠0 := by intro h;rw [h,natDegree_zero] at hd;omega
  have prod := (mul_eq_zero.mp value).resolve_left (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hn))
  obtain ⟨z,hz,hval⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp prod)
  have root := isRoot_of_mem_roots hz
  change H.eval z=0 at root
  rw [heq] at root
  rw [seq] at hval
  exact no_double_root j (by simpa using root) (by simpa using hval)

#print axioms discriminant_ne_zero
end CunninghamChain.JonesFactorCounting
