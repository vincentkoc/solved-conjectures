import Green33DefectOnePrimeTiles
import Green33DefectOneHallDescent

/-! Tijdeman dilation for finite abelian tilings, allowing all
multipliers coprime to the cardinality of the dilated tile. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem coprime_tile (B:Mask G) (pb:∀ x,0≤B.coeff x) (a n:ℕ) (pos:0<n) (cp:a.Coprime n)
    (A:Mask G) (mass:total A=a) (pa:∀ x,0≤A.coeff x) (tile:A*B=whole G):
    push (scale n _) A*B=whole G:=by
  induction n using Nat.recOnMul generalizing A with
  | zero=>omega
  | one=>
    have id:push (scale 1 G) A=A:=by
      conv_lhs=>rw [←expand A,vector,map_sum]
      conv_rhs=>rw [←expand A,vector]
      apply sum_congr rfl;intro x _
      rw [push_point,scale_eval,one_nsmul]
    rwa [id]
  | prime p hp=>
    let _ : Fact p.Prime:=⟨hp⟩
    exact prime_tile _ _ a p cp mass pa pb tile
  | mul i j hi hj=>
    have un:=Nat.coprime_mul_iff_right.mp cp
    have ip:=Nat.pos_of_mul_pos_right pos
    have jp:=Nat.pos_of_mul_pos_left pos
    rw [scale_mul]
    exact hi ip un.1 _ ((push_mass _ _).trans mass) (fun z=>by rw [push_coeff];exact sum_nonneg (fun x _=>pa x)) (hj jp un.2 A mass pa tile)

#print axioms coprime_tile
end
end Green33FiniteDefectOne
