import Green33DefectOneMarginalParameters
import Green33DefectOneParityData

/-! Odd quotients of orders dividing m and m+1 constrain the
parameters of every centered basis at defect one. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect Green33ReflectionRigidity
open scoped Classical Pointwise
variable {G E F:Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup F]
    [Fintype G] [Fintype E] [Fintype F] [DecidableEq G] [DecidableEq E] [DecidableEq F]

theorem odd_quotients (D:Finset G) (m:ℕ) (large:3≤ m) (k:D.card=2*m+1)
    (stable:reflectedPart D 0=D) (full:D+D=univ) (size:D.card^2=2*Fintype.card G+1)
    (π:G→+ZMod 2) (sur:Function.Surjective π) (P:LayerData D π m)
    (p:G→+E) (q:G→+F) (ps:Function.Surjective p) (qs:Function.Surjective q)
    (oe:Odd (Fintype.card E)) (of':Odd (Fintype.card F)) (ed:Fintype.card E∣m) (fd:Fintype.card F∣m+1):
    (Fintype.card E=m → Fintype.card F=1) ∧ (Fintype.card F=m+1 → Fintype.card E=1):=by
  let f:=p.prod q
  have near:m.Coprime (m+1):=Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have cp:=near.of_dvd_left ed
  have cf:=near.of_dvd_right fd
  have disj:=cp.of_dvd_right fd
  have onto:Function.Surjective f:=coprime_product p q ps qs disj
  let C:=2*(m+1)
  have cunit:C.Coprime (Fintype.card E):=Nat.coprime_mul_iff_left.mpr ⟨oe.coprime_two_left,cp.symm⟩
  have op:Odd (Fintype.card (E×F)):=by rw [Fintype.card_prod];exact oe.mul of'
  have div:=hall_marginal π sur f onto oe of' P.X P.Y m (m+1) C (by omega) (by omega) (by dsimp [C];omega)
    P.massX P.massY P.posX P.posY P.tile cf cunit disj.symm (P.project k size stable full f onto op)
  have first:(AddMonoidHom.fst E F).comp f=p:=by ext z;rfl
  rw [first] at div
  let A:=push p P.X
  let B:=push p P.Y
  have un:∀ x y:E,A.coeff x=A.coeff y:=
    half_projection π sur p ps oe P.Y P.X (m+1) (by omega) P.massY P.posY P.posX
      ((mul_comm ..).trans P.tile) cp.symm
  have eq:=P.project k size stable full p ps oe
  rw [map_add] at eq
  have mixed:=half_plain π sur p ps oe P.X P.Y P.tile
  have law:=split_law A B C _ mixed eq
  obtain ⟨L,law'⟩:=residual_law A B C _ oe un law
  exact marginal_parameters B m _ large oe of' ((push_mass p P.Y).trans P.massY)
    (fun z=>by dsimp only [B];rw [push_coeff];exact sum_nonneg (fun x _=>P.posY x))
    (push_symmetric _ _ P.symY) div L law'

#print axioms odd_quotients
end
end Green33FiniteDefectOne
