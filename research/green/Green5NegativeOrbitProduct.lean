import Green5UnipotentOrbits

/-! # When one negative unipotent class and the negative identity form a product-free set -/

open scoped MatrixGroups
open Matrix Green5RegularTraceClasses Green5UnipotentOrbits

namespace Green5NegativeOrbitProduct

variable {K : Type*} [Field K]

def negPoint (t x y : K) := point (-1) t (by ring) x y

def family (t : K) : Set SL(2, K) := Set.range (fun v : K × K ↦ negPoint t v.1 v.2)

theorem trace_neg (t x y : K) : tr (negPoint t x y) = -2 := by
  simpa [negPoint] using trace_point (-1:K) t (by ring) x y

theorem trace_mul (t x y u v : K) :
    tr (negPoint t x y * negPoint t u v) = 2-t ^ 2 * (x * v-y * u) ^ 2 := by
  let A := !![-1-t * x*y, t * x ^ 2;-t * y ^ 2, -1+t * x*y] * !![-1-t * u*v, t * u ^ 2;-t * v ^ 2, -1+t * u*v]
  change A 0 0+A 1 1 = _
  simp [A]
  ring

def wedge (g : SL(2, K)) (x y : K) := g 1 0 * x ^ 2+(g 1 1-g 0 0) * x*y-g 0 1 * y ^ 2

theorem wedge_neg (t a b x y : K) :
    wedge (negPoint t a b) x y = -t * (x * b-y * a) ^ 2 := by
  change -t * b ^ 2 * x ^ 2+((-1+t * a*b)-(-1-t * a*b)) * x*y-t * a ^ 2 * y ^ 2 = _
  ring

theorem wedge_mul (t x y u v : K) :
    wedge (negPoint t x y * negPoint t u v) x y = t * (x * v-y * u) ^ 2 := by
  let A := !![-1-t * x*y, t * x ^ 2;-t * y ^ 2, -1+t * x*y] * !![-1-t * u*v, t * u ^ 2;-t * v ^ 2, -1+t * u*v]
  change A 1 0 * x ^ 2+(A 1 1-A 0 0) * x*y-A 0 1 * y ^ 2 = _
  simp [A]
  ring

theorem product_free (hTwo : (2:K) ≠ 0) (hn : ¬IsSquare (-1:K)) (t : K) (ht : t ≠ 0) :
    IsProductFree (family t) := by
  apply isProductFree_iff.mpr
  rintro _ ⟨⟨x, y⟩, rfl⟩ _ ⟨⟨u, v⟩, rfl⟩ ⟨⟨a, b⟩, he⟩
  change negPoint t a b = negPoint t x y * negPoint t u v at he
  have htr := congrArg tr he
  rw [trace_mul, trace_neg] at htr
  have hw := congrArg (fun g ↦ wedge g x y) he
  change wedge (negPoint t a b) x y = wedge (negPoint t x y * negPoint t u v) x y at hw
  rw [wedge_neg, wedge_mul] at hw
  have hd : x * v-y * u ≠ 0 := by
    intro h
    rw [h] at htr
    have hz : (2:K) * 2 = 0 := by linear_combination -htr
    exact (mul_ne_zero hTwo hTwo) hz
  apply hn
  refine ⟨(x * b-y * a)/(x * v-y * u), ?_⟩
  field_simp [hd]
  apply mul_left_cancel₀ ht
  linear_combination hw

end Green5NegativeOrbitProduct
