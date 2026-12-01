import HosoyaEvenMotionImage

/-! At conductors divisible by 220 the mod-four slope and the two
quadratic slope characters determine the affine translation parities. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction Erdos478.FrobeniusCounts
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

def quarticSign (u : (ZMod 4)ˣ) : ℤ := if u=1 then 1 else -1
theorem quartic_neg : ∀ u : (ZMod 4)ˣ,quarticSign (-u)= -quarticSign u := by decide +kernel
theorem signed_cube : ∀ u : (ZMod 4)ˣ,u≠1 → u.val.val=3 := by decide +kernel
theorem five_neg {n : ℕ} (h : 5∣n) (u : (ZMod n)ˣ) :
    Layer.cycloChar h (-u)=Layer.cycloChar h u := by
  unfold Layer.cycloChar
  rw [unitAt_neg,Units.val_neg,←neg_one_mul (unitAt h u).val,map_mul,QuadraticPeriod.char5_neg_one,one_mul]

variable {K : Type*} [Field K] [Algebra ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)
local instance : CharZero K := Algebra.charZero_of_charZero ℚ K

def fourthRoot (h : 4∣n) := (L.atDivisor (Nat.div_mul_cancel h)).z

theorem fourth_sq (h : 4∣n) : (fourthRoot L h)^2= -1 := by
  let Q := L.atDivisor (Nat.div_mul_cancel h)
  have root := Q.primitive
  change Q.z^2= -1
  exact (sq_eq_one_iff.mp (show (Q.z^2)^2=1 by simpa only [←pow_mul] using root.pow_eq_one)).resolve_left
    (root.pow_ne_one_of_pos_of_lt (by decide : 2≠0) (by decide : 2<4))

theorem fourth_exponent (h : 4∣n) (g : Aut K) {u : (ZMod n)ˣ} (ex : L.phase u.val=g L.z) :
    g (fourthRoot L h)=(quarticSign (unitAt h u):K)*fourthRoot L h := by
  have eq := L.lower_exponent h ex
  change g (fourthRoot L h)=(fourthRoot L h)^(unitAt h u).val.val at eq
  rw [eq]
  by_cases pos : unitAt h u=1
  · rw [pos,show ((1 : (ZMod 4)ˣ).val.val)=1 by decide]
    simp [quarticSign]
  · rw [signed_cube _ pos,pow_succ,fourth_sq,quarticSign,if_neg pos]
    simp

def componentSign (h4 : 4∣n) (h5 : 5∣n) (h11 : 11∣n) (M : Motion n) (b : Bool) : ℤ :=
  quarticSign (unitAt h4 M.slope)*(if b then Layer.cycloChar h11 M.slope else Layer.cycloChar h5 M.slope)

theorem fourth_slope (h4 : 4∣n) (h5 : 5∣n) (h11 : 11∣n) (g : Aut K) :
    g (fourthRoot L h4)=(componentSign h4 h5 h11 (L.action g) false:K)*fourthRoot L h4 := by
  obtain ⟨u,ex⟩ := L.exponent g
  have dg := L.disc_character h5 ex
  have ch := quadraticChar_dichotomy (unitAt h5 u).ne_zero
  change Layer.cycloChar h5 u=1 ∨ Layer.cycloChar h5 u= -1 at ch
  rw [fourth_exponent L h4 g ex]
  rcases ch with plus|minus
  · simp [componentSign,L.slope_fixed ex (by simpa [plus] using dg),plus]
  · simp [componentSign,L.slope_reversed ex (by simpa [minus] using dg),unitAt_neg,quartic_neg,five_neg,minus]

theorem eleven_slope (h4 : 4∣n) (h5 : 5∣n) (h11 : 11∣n) (g : Aut K) :
    let v := elevenRoot L (fourthRoot L h4) h11
    g v=(componentSign h4 h5 h11 (L.action g) true:K)*v := by
  let i := fourthRoot L h4
  have hi := fourth_sq L h4
  have nz : i≠0 := fun z => by change i^2= -1 at hi;rw [z] at hi;norm_num at hi
  have eq := imaginary_character i hi g
  have f := fourth_slope L h4 h5 h11 g
  have coeff := mul_right_cancel₀ nz (eq.symm.trans f)
  have act := eleven_slope_character L i hi h5 h11 g
  rw [coeff] at act
  have ch := quadraticChar_dichotomy (unitAt h5 (L.action g).slope).ne_zero
  change Layer.cycloChar h5 (L.action g).slope=1 ∨ Layer.cycloChar h5 (L.action g).slope= -1 at ch
  rcases ch with plus|minus
  · simpa [componentSign,signProduct,plus,mul_assoc,i] using act
  · simpa [componentSign,signProduct,minus,mul_assoc,i] using act

#print axioms fourth_slope
#print axioms eleven_slope
end
end Arxiv.«2211.10788».NormEuler
