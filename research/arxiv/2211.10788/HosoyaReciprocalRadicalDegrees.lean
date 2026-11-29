import HosoyaEvenRadicalDegree
import Mathlib.FieldTheory.KummerExtension

/-! Inverting one generator and the product preserves the paired splitting degree. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Polynomial HosoyaEvenRadicals
noncomputable section

theorem reciprocal_degree {E : Type*} [Field E] {n : ℕ} (hn : 0<n)
    {ζ a b : E} (p : IsPrimitiveRoot ζ n) (na : a≠0) (nb : b≠0) :
    Module.finrank E ((X^n-C a⁻¹)*(X^n-C (a*b)⁻¹)).SplittingField =
      Module.finrank E ((X^n-C a)*(X^n-C b)).SplittingField := by
  let L (x y : E) := ((X^n-C x)*(X^n-C y)).SplittingField
  have bound {x y c d : E} {r s : L c d}
      (hr : r^n=algebraMap E (L c d) x) (hs : s^n=algebraMap E (L c d) y) :
      Module.finrank E (L x y) ≤ Module.finrank E (L c d) := by
    let f := algebraMap E (L c d)
    have primitive := p.map_of_injective f.injective
    have split : (((X^n-C x)*(X^n-C y)).map f).Splits := by
      simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
      exact (X_pow_sub_C_splits_of_isPrimitiveRoot primitive hr).mul
        (X_pow_sub_C_splits_of_isPrimitiveRoot primitive hs)
    let h : L x y →ₐ[E] L c d := IsSplittingField.lift (L x y) _ split
    exact LinearMap.finrank_le_finrank_of_injective (f:=h.toLinearMap) h.injective
  apply le_antisymm
  · obtain ⟨r,s,hr,hs,_⟩ := pair_root_generators hn p na nb
    apply bound (r:=r⁻¹) (s:=(r*s)⁻¹)
    · rw [inv_pow,hr,map_inv₀]
    · rw [inv_pow,mul_pow,hr,hs,map_inv₀,map_mul]
  · obtain ⟨r,s,hr,hs,_⟩ := pair_root_generators hn p (inv_ne_zero na) (inv_ne_zero (mul_ne_zero na nb))
    let f := algebraMap E (L a⁻¹ (a*b)⁻¹)
    change r^n=f a⁻¹ at hr
    change s^n=f (a*b)⁻¹ at hs
    apply bound (r:=r⁻¹) (s:=r/s)
    · rw [inv_pow,hr,map_inv₀ f a,inv_inv]
    · rw [div_pow,hr,hs,←map_div₀]
      congr 1
      field_simp

#print axioms reciprocal_degree
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
