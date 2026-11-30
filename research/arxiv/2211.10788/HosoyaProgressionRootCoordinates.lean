import HosoyaOddDicksonRootAction
import HosoyaCompositeFactorSpectrum

/-! The roots of a progression form in the common Hosoya radical field. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Layer
open Polynomial HosoyaRadicalClasses
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

def goldenRoot := L.incl phi
def conjugateRoot := 1-L.goldenRoot

omit [NeZero n] in
theorem golden_pair :
    L.goldenRoot^2=L.goldenRoot+1 ∧ L.conjugateRoot^2=L.conjugateRoot+1 ∧
    L.goldenRoot≠L.conjugateRoot ∧ L.goldenRoot≠0 ∧ 3+L.goldenRoot≠0 := by
  have hp : phi^2=phi+1 := by simp [phi,sq,QuadraticAlgebra.omega_mul_omega_eq_add,add_comm]
  have h : L.goldenRoot^2=L.goldenRoot+1 := by simpa [goldenRoot] using congrArg L.incl hp
  refine ⟨h,by unfold conjugateRoot;linear_combination h,?_,?_,?_⟩
  · intro eq
    change L.goldenRoot=1-L.goldenRoot at eq
    have v : (5:K)=0 := by linear_combination -4*h+(2*L.goldenRoot-1)*eq
    exact (by norm_num : (5:K)≠0) v
  · intro eq
    simp [eq] at h
  · intro eq
    have : L.goldenRoot= -3 := by linear_combination eq
    norm_num [this] at h

omit [NeZero n] in
theorem radical_ratios :
    L.incl (ratio false)*L.goldenRoot=L.conjugateRoot ∧
    L.incl (ratio true)*(3+L.conjugateRoot)=3+L.goldenRoot := by
  obtain ⟨h,_⟩ := L.golden_pair
  have hu : L.incl (ratio false)=L.goldenRoot-2 := by simp [ratio,A,goldenRoot,_root_.map_ofNat]
  have hv : L.incl (ratio true)=(10+7*L.goldenRoot)/11 := by simp [ratio,B,goldenRoot,_root_.map_ofNat]
  rw [hu,hv]
  unfold conjugateRoot
  constructor
  · linear_combination h
  · field_simp
    linear_combination -7*h

def progressionPhase (r : ℕ) (i : ZMod n) := L.lift false^r / L.lift true * L.phase i

theorem progression_power (r : ℕ) (i : ZMod n) :
    (3+L.goldenRoot)*L.goldenRoot^r * L.progressionPhase r i^n =
      (3+L.conjugateRoot)*L.conjugateRoot^r := by
  obtain ⟨ha,hb⟩ := L.radical_ratios
  rw [progressionPhase,mul_pow,div_pow,←pow_mul,mul_comm r n,pow_mul,L.power,L.power,L.phase_pow,mul_one]
  have nz : L.incl (ratio true)≠0 := L.power true ▸ pow_ne_zero n (L.lift_ne true)
  calc
    _ = (3+L.conjugateRoot)*(L.incl (ratio false)*L.goldenRoot)^r := by
      rw [←hb,mul_pow]
      field_simp
    _ = _ := by rw [ha]

theorem progressionPhase_ne_one (r : ℕ) (i : ZMod n) : L.progressionPhase r i≠1 := by
  intro eq
  have h := L.progression_power r i
  rw [eq,one_pow,mul_one] at h
  obtain ⟨ha,hb,hab,_⟩ := L.golden_pair
  have dif := upper_form_conjugates ha hb (0:K) 0 r 0
  simp only [upperIndexForm,pow_zero,mul_one,h,sub_self] at dif
  have up : 0<lucasFibonacciSum r := by
    unfold lucasFibonacciSum
    have := Nat.fib_pos.mpr (show 0<r+2 by omega)
    omega
  exact (mul_ne_zero (sub_ne_zero.mpr hab) (Nat.cast_ne_zero.mpr up.ne')) dif

def progressionRoot (r : ℕ) (i : ZMod n) :=
  (L.goldenRoot-L.progressionPhase r i*L.conjugateRoot)/(L.progressionPhase r i-1)

theorem progression_chart (r : ℕ) (i : ZMod n) :
    L.progressionRoot r i+L.conjugateRoot≠0 ∧
    (L.progressionRoot r i+L.goldenRoot)/(L.progressionRoot r i+L.conjugateRoot)=L.progressionPhase r i := by
  obtain ⟨_,_,hab,_⟩ := L.golden_pair
  have den := sub_ne_zero.mpr (L.progressionPhase_ne_one r i)
  have id : L.progressionRoot r i+L.conjugateRoot=(L.goldenRoot-L.conjugateRoot)/(L.progressionPhase r i-1) := by
    unfold progressionRoot
    field_simp
    ring
  have nz := id ▸ div_ne_zero (sub_ne_zero.mpr hab) den
  refine ⟨nz,(div_eq_iff nz).mpr ?_⟩
  unfold progressionRoot
  field_simp
  ring

theorem progression_root_zero (r : ℕ) (i : ZMod n) :
    ((upperIndexPolynomial r n).map (Int.castRingHom K)).eval (L.progressionRoot r i)=0 := by
  obtain ⟨ha,hb,hab,an,cn⟩ := L.golden_pair
  change ((upperIndexPolynomial r n).map (Int.castRingHom K)).aeval (L.progressionRoot r i)=0
  rw [upperIndexPolynomial_aeval]
  apply (upperIndexForm_affine_fiber ha hb hab (mul_ne_zero cn (pow_ne_zero r an)) (NeZero.pos n)).mpr
  obtain ⟨nz,eq⟩ := L.progression_chart r i
  refine ⟨nz,?_⟩
  rw [eq,eq_div_iff (mul_ne_zero cn (pow_ne_zero r an)),mul_comm]
  exact L.progression_power r i

theorem progressionRoot_injective (r : ℕ) : Function.Injective (L.progressionRoot r) := by
  intro i j h
  have eq := (L.progression_chart r i).2.symm.trans (h ▸ (L.progression_chart r j).2)
  exact L.phase_injective (mul_left_cancel₀ (div_ne_zero (pow_ne_zero _ (L.lift_ne false)) (L.lift_ne true)) eq)

#print axioms progression_root_zero
#print axioms progressionRoot_injective
end
end Arxiv.«2211.10788».OddHosoyaAction.Layer
