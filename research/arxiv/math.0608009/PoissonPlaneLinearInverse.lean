import PoissonPlaneCoordinateForms

/-! Two-sided polynomial inverse in the linear-coordinate case. -/

set_option pp.fullNames true

open Polynomial
namespace Arxiv.«math.0608009».LeadingCoordinates

variable {K : Type*} [Field K]

theorem plane_ext {f g : Plane K →ₐ[K] Plane K} (hx : f px = g px) (hy : f py = g py) :
    f = g := by
  apply MvPolynomial.algHom_ext
  rintro (i | i) <;> obtain rfl : i = 0 := Subsingleton.elim _ _
  · exact hx
  · exact hy

theorem inverse_normal_form (φ : Plane K →ₐ[K] Plane K) (a u v : K) (b H : K[X])
    (au : a*u = -1) (hy : φ py = aeval (φ px) H + (MvPolynomial.C u * px + MvPolynomial.C v))
    (hx : φ px = MvPolynomial.C a * py + aeval px b) :
    Function.Bijective φ := by
  let A := (MvPolynomial.C a : Plane K)
  let U := (MvPolynomial.C u : Plane K)
  let V := (MvPolynomial.C v : Plane K)
  have unit : A*U = -1 := by simp [A,U,←map_mul,au]
  let s : Plane K := -A * (py - aeval px H - V)
  let t : Plane K := -U * (px - aeval s b)
  let ψ : Plane K →ₐ[K] Plane K := MvPolynomial.aeval (Sum.elim (fun _ => s) (fun _ => t))
  have sx : ψ px = s := by simp [ψ,px]
  have sy : ψ py = t := by simp [ψ,py]
  have comm (f : Plane K →ₐ[K] Plane K) : f A = A ∧ f U = U ∧ f V = V := by
    simp [A,U,V]
  change φ py = aeval (φ px) H + (U*px + V) at hy
  change φ px = A * py + aeval px b at hx
  have fs : φ s = px := by
    simp only [s, map_mul,map_neg,map_sub,←aeval_algHom_apply,(comm φ).1,(comm φ).2.2,hy]
    linear_combination -px * unit
  have ft : φ t = py := by
    simp only [t, map_mul,map_neg,map_sub,←aeval_algHom_apply,(comm φ).2.1,fs,hx]
    linear_combination -py * unit
  have gx : ψ (φ px) = px := by
    rw [hx,map_add,map_mul,←aeval_algHom_apply,(comm ψ).1,sy,sx]
    dsimp only [t]
    linear_combination -(px - aeval s b) * unit
  have gy : ψ (φ py) = py := by
    rw [hy,map_add,map_add,map_mul,←aeval_algHom_apply,(comm ψ).2.1,(comm ψ).2.2,gx,sx]
    dsimp only [s]
    linear_combination -(py - aeval px H - V) * unit
  have fg : φ.comp ψ = AlgHom.id K (Plane K) :=
    plane_ext (show φ (ψ px) = px by rw [sx,fs]) (show φ (ψ py) = py by rw [sy,ft])
  have gf : ψ.comp φ = AlgHom.id K (Plane K) := plane_ext gx gy
  exact ⟨(show Function.LeftInverse ψ φ from fun p => DFunLike.congr_fun gf p).injective,
    (show Function.RightInverse ψ φ from fun p => DFunLike.congr_fun fg p).surjective⟩

theorem original_linear [CharZero K] (φ : Plane K →ₐ[K] Plane K) (h : IsPoissonEndomorphism φ)
    (hd : (coords (φ px)).natDegree = 1) : Function.Bijective φ := by
  obtain ⟨a,u,v,b,H,unit,hy,hx⟩ := original_normal_form φ h hd
  exact inverse_normal_form φ a u v b H unit hy hx

#print axioms Arxiv.«math.0608009».LeadingCoordinates.plane_ext
#print axioms Arxiv.«math.0608009».LeadingCoordinates.inverse_normal_form
#print axioms Arxiv.«math.0608009».LeadingCoordinates.original_linear

end Arxiv.«math.0608009».LeadingCoordinates
