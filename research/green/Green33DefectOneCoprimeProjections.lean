import Green33DefectOneCoprimeTiles

/-! A direct tiling projects uniformly on the factor coprime to the
opposite tile size. The dilation killing that factor gives the count. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]

omit [Fintype K] [DecidableEq K] in
theorem push_scale (φ:G→+K) (n:ℕ) (A:Mask G):
    push φ (push (scale n G) A)=push (scale n K) (push φ A):=by
  rw [push_comp,push_comp]
  congr 2
  apply AddMonoidHom.ext
  intro x
  exact map_nsmul φ n x

omit [Fintype K] in
theorem collapsed (φ:G→+K) (zero:∀ x:G,φ x=0) (A:Mask G):push φ A=(total A:Mask K):=by
  ext z
  rw [push_coeff]
  simp only [zero,AddMonoidAlgebra.intCast_def,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Int.cast_id]
  by_cases h:(0:K)=z
  · simp [h,total]
  · simp [h]

theorem coprime_projection (A B:Mask G) (a:ℕ) (ap:0<a) (mass:total A=a)
    (pa:∀ x,0≤A.coeff x) (pb:∀ x,0≤B.coeff x) (tile:A*B=whole G)
    (φ:G→+K) (sur:Function.Surjective φ) (cp:a.Coprime (Fintype.card K)):
    ∀ x y:K,(push φ B).coeff x=(push φ B).coeff y:=by
  let n:=Fintype.card K
  have eq:=congrArg (push φ) (coprime_tile B pb a n Fintype.card_pos cp A mass pa tile)
  simp only [map_mul,push_whole φ sur,push_scale] at eq
  have kill (x:K):scale n K x=0:=card_nsmul_eq_zero
  rw [collapsed _ kill,total,push_mass,←show total A=(∑ x:G,A.coeff x) from rfl,mass,Int.cast_natCast] at eq
  have row (z:K): (a:ℤ)*(push φ B).coeff z=(groupFiber φ 0).card:=by
    have h:=congrArg (fun X:Mask K=>X.coeff z) eq
    simpa only [show (a:Mask K)=((a:ℤ):Mask K) by simp,show ((groupFiber φ 0).card:Mask K)=(((groupFiber φ 0).card:ℤ):Mask K) by simp,
      scalar_coeff,whole,vector_coeff,mul_one] using h
  exact fun x y=>mul_left_cancel₀ (show (a:ℤ)≠0 by exact_mod_cast ap.ne') ((row x).trans (row y).symm)

#print axioms coprime_projection
end
end Green33FiniteDefectOne
