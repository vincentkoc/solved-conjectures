import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Niven
import Mathlib.Tactic

/-! Arithmetic separation of integer approximations to an affine sequence
whose slope and twice-offset come from algebraic integers. -/
namespace Green33SquareRootSieve
open Finset
open scoped Topology Classical

/-- Any point outside the complex integer lattice has positive distance from that lattice. -/
theorem integer_lattice_separation {z:ℂ} (off:∀ n:ℤ,z≠n) :
    ∃ δ:ℝ,0 < δ ∧ ∀ n:ℤ,δ ≤ ‖(n:ℂ)-z‖ := by
  have nh:z∈(Set.range ((↑):ℤ→ℂ))ᶜ := by rintro ⟨n,hn⟩;exact off n hn.symm
  obtain ⟨δ,dp,ball⟩:=Metric.isOpen_iff.mp Complex.isClosed_range_intCast.isOpen_compl z nh
  refine ⟨δ,dp,fun n=>?_⟩
  by_contra! lt
  exact (ball (show (n:ℂ)∈Metric.ball z δ from by simpa [Metric.mem_ball, dist_eq_norm] using lt)) ⟨n,rfl⟩

/-- A half plus an algebraic integer cannot be an ordinary integer. -/
theorem half_not_int {U:ℂ} (integral:IsIntegral ℤ (U-1/2)) (n:ℤ) : U≠n := by
  intro eq
  have rat:∃ q:ℚ,U-1/2=q := ⟨(n:ℚ)-1/2,by rw [eq];push_cast;ring⟩
  obtain ⟨m,hm⟩:=integral.exists_int_iff_exists_rat.mp rat
  have e:(2:ℂ)*m=2*n-1 := by rw [←hm,eq];ring
  have z:2*m=2*n-1:=by exact_mod_cast e
  omega

/-- At every fixed positive separation h, either the entire affine
sequence stays uniformly away from the integers, or two values separated
by h cannot both be arbitrarily close to integers. -/
theorem fixed_separation {T U:ℂ} (slope:IsIntegral ℤ T) (offset:IsIntegral ℤ (U-1/2))
    (h:ℕ) (hp:0 < h) : ∃ δ:ℝ,0 < δ ∧ ∀ v:ℕ,∀ z y:ℤ,
    δ ≤ max ‖(z:ℂ)-v*T-U‖ ‖(y:ℂ)-(v+h:ℕ)*T-U‖ := by
  by_cases rat:∃ q:ℚ,T=q
  · obtain ⟨t,eq⟩:=slope.exists_int_iff_exists_rat.mp rat
    obtain ⟨δ,pos,bound⟩:=integer_lattice_separation (half_not_int offset)
    refine ⟨δ,pos,fun v z y=>?_⟩
    rw [eq]
    apply le_trans _ (le_max_left ..)
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using bound (z-(v:ℤ)*t)
  have off (n:ℤ):(h:ℂ)*T≠n := by
    intro eq
    apply rat
    refine ⟨(n:ℚ)/h,?_⟩
    push_cast
    exact (eq_div_iff (by exact_mod_cast hp.ne' : (h:ℂ)≠0)).mpr (by rw [mul_comm T (h:ℂ)];exact eq)
  obtain ⟨δ,pos,bound⟩:=integer_lattice_separation off
  refine ⟨δ/2,by positivity,?_⟩
  intro v z y
  let a:ℂ:=z-v*T-U
  let b:ℂ:=y-(v+h:ℕ)*T-U
  have dist:=bound (y-z)
  rw [show (((y-z:ℤ):ℂ)-(h:ℂ)*T)=b-a by dsimp [a,b];push_cast;ring] at dist
  have tri:=norm_sub_le b a
  change δ/2 ≤ max ‖a‖ ‖b‖
  linarith only [dist,tri,le_max_left ‖a‖ ‖b‖,le_max_right ‖a‖ ‖b‖]

#print axioms integer_lattice_separation
#print axioms half_not_int
#print axioms fixed_separation
end Green33SquareRootSieve
