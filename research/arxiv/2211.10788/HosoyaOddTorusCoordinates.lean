import HosoyaRadicalTorusIdentification

/-! Coordinates for the two Dickson root sets at an arbitrary positive radical level. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Polynomial QuinticTests DicksonModels DicksonDivisors PrimaryObstructions Erdos478.FrobeniusCounts
open HosoyaRadicalClasses
noncomputable section

def ratio (b : Bool) : Golden := if b then B else A

theorem ratio_coordinate (b : Bool) : ratio b=torusValue (2*phi-1) b := by
  cases b
  · exact torus_coordinates.2.1.symm
  · exact torus_coordinates.2.2.symm

structure Layer (K : Type*) [Field K] [Algebra ℚ K] (n : ℕ) where
  incl : Golden →ₐ[ℚ] K
  z : K
  primitive : IsPrimitiveRoot z n
  lift : Bool → K
  power : ∀ b, lift b^n=incl (ratio b)

namespace Layer
variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

def disc := L.incl (2*phi-1)
def phase (i : ZMod n) := L.z^i.val

omit [NeZero n] in
theorem disc_sq : L.disc^2=5 := by rw [disc,←map_pow,torus_coordinates.1,_root_.map_ofNat]

omit [NeZero n] in
theorem map_ratio (b : Bool) : L.incl (ratio b)=torusValue L.disc b := by
  rw [ratio_coordinate]
  cases b <;> simp [torusValue,disc,_root_.map_ofNat]

theorem lift_ne (b : Bool) : L.lift b≠0 := by
  have pair := (torus_pair L.disc_sq b).2
  rw [←L.map_ratio,←L.power] at pair
  intro eq
  rw [eq,zero_pow (NeZero.ne n),zero_mul] at pair
  exact zero_ne_one pair

omit [NeZero n] in
theorem lift_trace (b : Bool) : traceValue ((L.lift b)^n)=level b := by
  obtain ⟨h,e⟩ := torus_pair L.disc_sq b
  rw [L.power,L.map_ratio,traceValue,inv_eq_of_mul_eq_one_right e]
  exact h

theorem asymmetric (b : Bool) : (L.lift b)^n ≠ ((L.lift b)^n)⁻¹ := by
  let a := (L.lift b)^n
  have na : a≠0 := pow_ne_zero _ (L.lift_ne b)
  have tr : a+a⁻¹=level b := L.lift_trace b
  intro eq
  have sq : a^2=1 := (show a^2=a*a⁻¹ from by rw [sq]; exact congrArg (a*·) eq).trans (mul_inv_cancel₀ na)
  rcases sq_eq_one_iff.mp sq with h|h <;> cases b <;> norm_num [h,level] at tr

omit [NeZero n] in
theorem phase_pow (i : ZMod n) : L.phase i^n=1 := by
  rw [phase,←pow_mul,mul_comm i.val n,pow_mul,L.primitive.pow_eq_one,one_pow]

theorem phase_ne (i : ZMod n) : L.phase i≠0 := pow_ne_zero _ (L.primitive.ne_zero (NeZero.ne n))

theorem phase_add (i j : ZMod n) : L.phase (i+j)=L.phase i*L.phase j := by
  simp only [phase,ZMod.val_add,←pow_add]
  simpa only [←L.primitive.eq_orderOf] using pow_mod_orderOf L.z (i.val+j.val)

theorem phase_neg (i : ZMod n) : L.phase (-i)=(L.phase i)⁻¹ := by
  apply mul_right_cancel₀ (L.phase_ne i)
  rw [←L.phase_add,neg_add_cancel,inv_mul_cancel₀ (L.phase_ne i)]
  simp [phase]

omit [NeZero n] in
theorem phase_mul (i j : ZMod n) : L.phase (i*j)=(L.phase i)^j.val := by
  simp only [phase,ZMod.val_mul,←pow_mul]
  simpa only [←L.primitive.eq_orderOf] using pow_mod_orderOf L.z (i.val*j.val)

theorem phase_injective : Function.Injective L.phase := fun i j h =>
  ZMod.val_injective n (L.primitive.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h)

theorem phase_exists {x : K} (h : x^n=1) : ∃ i : ZMod n, L.phase i=x := by
  obtain ⟨a,lt,eq⟩ := L.primitive.eq_pow_of_pow_eq_one h
  exact ⟨(a:ZMod n),by simpa only [phase,ZMod.val_natCast_of_lt lt] using eq⟩

omit [NeZero n] in
/-- One orientation applies to both radicals, even when the automorphism
interchanges the two real embeddings of the quadratic field. -/
theorem orientation (g : Aut K) :
    (∀ b, (g (L.lift b))^n=(L.lift b)^n) ∨
    (∀ b, (g (L.lift b))^n=((L.lift b)^n)⁻¹) := by
  have sq : (g L.disc)^2=L.disc^2 := by rw [←map_pow,L.disc_sq,_root_.map_ofNat]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · left
    intro b
    rw [←map_pow,L.power,L.map_ratio]
    cases b <;> simp [torusValue,h,_root_.map_ofNat]
  · right
    intro b
    rw [←map_pow,L.power,L.map_ratio,inv_eq_of_mul_eq_one_right (torus_pair L.disc_sq b).2]
    cases b <;> simp [torusValue,h,_root_.map_ofNat]

#print axioms orientation
end Layer
end
end Arxiv.«2211.10788».OddHosoyaAction
