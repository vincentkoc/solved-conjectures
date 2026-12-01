import CunninghamJonesEvenTraceResolvent
import CunninghamJonesEvenTraceHeight

/-! Specializing the coefficient obstruction in the constant of the Jones polynomial. -/
namespace CunninghamChain.JonesEvenTrace
open Polynomial Finset
open scoped Classical NNReal
noncomputable section
variable {I R T : Type*} [Fintype I] [CommRing R] [CommRing T]

def shifted (n : ℕ) (c : R) : R[X] := C c+∑ i ∈ range n, X^(i+1)

theorem shifted_map (n : ℕ) (c : R) (φ : R →+* T) :
    (shifted n c).map φ=shifted n (φ c) := by
  simp [shifted,Polynomial.map_sum]

def parameterPolynomial (n : ℕ) (A : ℤ[X]) (s : Finset I) : ℤ[X] :=
  obstruction A s (shifted n (X:ℤ[X]))

theorem parameter_eval (n : ℕ) (A : ℤ[X]) (s : Finset I) (c : R) :
    atValue (parameterPolynomial n A s) c=obstruction A s (shifted n c) := by
  let φ:=Polynomial.eval₂RingHom (Int.castRingHom R) c
  change φ (obstruction A s (shifted n X))=_
  rw [obstruction_map,shifted_map]
  simp [φ]

theorem shifted_succ (n : ℕ) (c : R) :
    shifted (n+1) c=shifted n c+X^(n+1) := by simp [shifted,sum_range_succ,add_assoc]

theorem shifted_coeff (n i : ℕ) (c : R) :
    (shifted n c).coeff i=if i=0 then c else if i≤n then 1 else 0 := by
  induction n with
  | zero => cases i <;> simp [shifted]
  | succ n ih =>
    rw [shifted_succ,coeff_add,ih,coeff_X_pow]
    split_ifs <;> first | omega | simp_all

theorem shifted_shape [Nontrivial R] {n : ℕ} (hn : 0<n) (c : R) :
    (shifted n c).Monic ∧ (shifted n c).natDegree=n := by
  have top : (shifted n c).coeff n=1 := by simp [shifted_coeff,hn.ne']
  have bound : (shifted n c).natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.mpr
    (fun k hk => by simp [shifted_coeff,show k≠0 by omega,not_le.mpr hk])
  have degree:=natDegree_eq_of_le_of_coeff_ne_zero bound (top.trans_ne one_ne_zero)
  exact ⟨by rwa [Monic,leadingCoeff,degree],degree⟩

theorem unit_fibre_radius {n : ℕ} (hn : 0<n) {c z : ℂ} (unit : ‖c‖=1)
    (root : (shifted n c).IsRoot z) : ‖z‖ ≤ 2 := by
  have mon := (shifted_shape hn c).1
  have lead : 1 ≤ ‖(shifted n c).leadingCoeff‖₊ := by simp [mon.leadingCoeff]
  have bounds (i : ℕ) : ‖(shifted n c).coeff i‖₊ ≤ 1 := by
    change ‖(shifted n c).coeff i‖ ≤ (1:ℝ)
    rw [shifted_coeff]
    split_ifs <;> simp_all
  have r:=(root.norm_lt_cauchyBound mon.ne_zero).le.trans (cauchy_of_coeff_bound _ lead bounds)
  exact_mod_cast r

def valueBound (A : ℤ[X]) : ℕ := ∑ i ∈ A.support, (A.coeff i).natAbs*2^i

theorem atValue_norm_bound (A : ℤ[X]) {z : ℂ} (small : ‖z‖ ≤ 2) :
    ‖atValue A z‖ ≤ valueBound A := by
  rw [atValue,eval₂_eq_sum]
  unfold Polynomial.sum valueBound
  push_cast
  apply norm_sum_le_of_le
  intro i _
  rw [norm_mul,norm_pow]
  have eq : ‖(Int.castRingHom ℂ) (A.coeff i)‖=((A.coeff i).natAbs:ℝ) := by
    rw [Int.coe_castRingHom,Complex.norm_intCast,←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  rw [eq]
  gcongr

#print axioms unit_fibre_radius
#print axioms parameter_eval
end
end CunninghamChain.JonesEvenTrace
