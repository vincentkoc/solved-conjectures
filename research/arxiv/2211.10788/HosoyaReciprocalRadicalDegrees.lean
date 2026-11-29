import HosoyaEvenRadicalDegree
import Mathlib.FieldTheory.KummerExtension

/-! Inverting one generator and the product preserves the paired splitting degree. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Polynomial HosoyaEvenRadicals
noncomputable section

theorem mixed_reciprocal_degree {E : Type*} [Field E] {n i j : ℕ} (hi : 0 < i) (hj : 0 < j) (size : n=i*j)
    {ζ a b : E} (p : IsPrimitiveRoot ζ n) (na : a≠0) (nb : b≠0) :
    Module.finrank E ((X^n-C a⁻¹)*(X^i-C (a*b)⁻¹)).SplittingField =
      Module.finrank E ((X^n-C a)*(X^i-C b)).SplittingField := by
  have hn : 0<n := size ▸ Nat.mul_pos hi hj
  have short : IsPrimitiveRoot (ζ^j) i := by
    have h := p.pow_of_dvd hj.ne' (show j∣n by rw [size];exact dvd_mul_left ..)
    simpa [size,Nat.mul_div_cancel _ hj] using h
  let L (x y : E) := ((X^n-C x)*(X^i-C y)).SplittingField
  have bound {x y c d : E} {r s : L c d}
      (hr : r^n=algebraMap E (L c d) x) (hs : s^i=algebraMap E (L c d) y) :
      Module.finrank E (L x y) ≤ Module.finrank E (L c d) := by
    let f := algebraMap E (L c d)
    have primitive := p.map_of_injective f.injective
    have small := short.map_of_injective f.injective
    have split : (((X^n-C x)*(X^i-C y)).map f).Splits := by
      simp only [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C]
      exact (X_pow_sub_C_splits_of_isPrimitiveRoot primitive hr).mul
        (X_pow_sub_C_splits_of_isPrimitiveRoot small hs)
    let h : L x y →ₐ[E] L c d := IsSplittingField.lift (L x y) _ split
    exact LinearMap.finrank_le_finrank_of_injective (f:=h.toLinearMap) h.injective
  apply le_antisymm
  · obtain ⟨r,s,hr,hs,_⟩ := unequal_root_generators hn hi p short na nb
    have hji : (r^j)^i=r^n := by rw [←pow_mul];exact congrArg (r^·) ((Nat.mul_comm j i).trans size.symm)
    apply bound (r:=r⁻¹) (s:=(r^j*s)⁻¹)
    · rw [inv_pow,hr,map_inv₀]
    · rw [inv_pow,mul_pow,hji,hr,hs,map_inv₀,map_mul]
  · obtain ⟨r,s,hr,hs,_⟩ := unequal_root_generators hn hi p short (inv_ne_zero na) (inv_ne_zero (mul_ne_zero na nb))
    let f := algebraMap E (L a⁻¹ (a*b)⁻¹)
    change r^n=f a⁻¹ at hr
    change s^i=f (a*b)⁻¹ at hs
    have hji : (r^j)^i=r^n := by rw [←pow_mul];exact congrArg (r^·) ((Nat.mul_comm j i).trans size.symm)
    apply bound (r:=r⁻¹) (s:=r^j/s)
    · rw [inv_pow,hr,map_inv₀ f a,inv_inv]
    · rw [div_pow,hji,hr,hs,←map_div₀]
      congr 1
      field_simp

theorem reciprocal_degree {E : Type*} [Field E] {n : ℕ} (hn : 0<n)
    {ζ a b : E} (p : IsPrimitiveRoot ζ n) (na : a≠0) (nb : b≠0) :
    Module.finrank E ((X^n-C a⁻¹)*(X^n-C (a*b)⁻¹)).SplittingField =
      Module.finrank E ((X^n-C a)*(X^n-C b)).SplittingField :=
  mixed_reciprocal_degree (n:=n) (i:=n) (j:=1) hn (by decide) (by simp) p na nb

#print axioms mixed_reciprocal_degree
#print axioms reciprocal_degree
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
