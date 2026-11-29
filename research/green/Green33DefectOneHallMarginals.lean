import Green33DefectOneMixedProjection

/-! On coprime odd quotient factors the smaller tile's prime divisors
force fibrewise uniformity of its partner. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical
variable {G K E F:Type} [AddCommGroup G] [AddCommGroup K] [AddCommGroup E] [AddCommGroup F]
    [Fintype G] [Fintype K] [Fintype E] [Fintype F] [DecidableEq G] [DecidableEq K] [DecidableEq E] [DecidableEq F]

theorem split_law (A B:Mask K) (C c:ℕ) (mixed:2*(A*B)=(c:Mask K)*whole K)
    (law:(A+B)^2+push (doubling _) (A+B)=(C:Mask K)+(2*c:Mask K)*whole K):
    A^2+push (doubling _) A+(B^2+push (doubling _) B)=(C:Mask K)+(c:Mask K)*whole K:=by
  rw [map_add] at law
  linear_combination law-mixed

theorem hall_marginal (π:G→+ZMod 2) (sur:Function.Surjective π) (φ:G→+(E×F)) (onto:Function.Surjective φ)
    (oe:Odd (Fintype.card E)) (of':Odd (Fintype.card F)) (X Y:Mask G) (a b C:ℕ) (ap:0<a) (bp:0<b) (pos:0<C)
    (ax:total X=a) (by':total Y=b) (px:∀ z,0≤X.coeff z) (py:∀ z,0≤Y.coeff z)
    (tile:X*Y=labels (groupFiber π 1)) (cp:a.Coprime (Fintype.card F)) (unit:C.Coprime (Fintype.card E))
    (disj:(Fintype.card F).Coprime (Fintype.card E))
    (law:(push φ (X+Y))^2+push (doubling _) (push φ (X+Y))=
      (C:Mask (E×F))+(2*((groupFiber φ 0).card:Mask (E×F)))*whole _):
    ∀ e:E,(Fintype.card F:ℤ)∣(push ((AddMonoidHom.fst E F).comp φ) Y).coeff e:=by
  let A:=push φ X
  let B:=push φ Y
  let ρ:=AddMonoidHom.snd E F
  have odd:Odd (Fintype.card (E×F)):=by rw [Fintype.card_prod];exact oe.mul of'
  have onto':Function.Surjective (ρ.comp φ):=by
    intro z;obtain ⟨g,h⟩:=onto (0,z);exact ⟨g,congrArg Prod.snd h⟩
  have bf (x y:F):(push ρ B).coeff x=(push ρ B).coeff y:=by
    dsimp only [B];rw [push_comp]
    exact half_projection π sur _ onto' of' X Y a ap ax px py tile cp x y
  have vf (x y:F):(push ρ (push (doubling _) B)).coeff x=(push ρ (push (doubling _) B)).coeff y:=by
    rw [doubled_push]
    exact doubled_uniform _ of' bf x y
  have h:=half_plain π sur φ onto odd X Y tile
  rw [map_add] at law
  have co:=split_law A B C _ h law
  obtain ⟨ab,av,ub,uv⟩:=mixed_projection π sur φ onto odd X Y a b ap bp ax by' px py tile
  have flat:=whole_factor C pos unit disj A B _ _ ((groupFiber φ 0).card:ℤ) (by simpa only [Int.cast_natCast] using co)
    ab av ub uv bf vf
  intro e;rw [←push_comp]
  exact row_divisibility B flat e

#print axioms split_law
#print axioms hall_marginal
end
end Green33FiniteDefectOne
