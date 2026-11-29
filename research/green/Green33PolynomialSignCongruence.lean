import Green33ExactModelGrid

/-! Rational square-root models impose a *single* sign modulo the whole
quotient order, after clearing one fixed common denominator. -/
namespace Green33PolynomialRigidity
open Finset Polynomial Filter Green33CoreSpectrum
open scoped Classical Topology
variable {K:Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem cleared_sign (S:Finset (Freq K)) (non:1<Fintype.card K) (y:K→ℤ)
    (integer:∀ x,mask (pattern S) x=(y x:ℂ))
    (h c:ZMod (Fintype.card K)) (unit:IsUnit c)
    (data:∀ x,h*(y x:ZMod (Fintype.card K))= -c) : c=h ∨ c= -h := by
  have prod:IsUnit (h*(y 0:ZMod (Fintype.card K))):=by rw [data];exact unit.neg
  have bit (j:Freq K):pattern S j=1 ∨ pattern S j= -1:=by simp only [pattern];split_ifs <;> simp
  rcases common_mask_sign _ bit non y integer h (-c) (isUnit_of_mul_isUnit_left prod) data with pos|neg
  · right;linear_combination -pos
  · left;linear_combination -neg

theorem integral_model_sign (half:∀ z:K,∃ u,u+u=z) (odd:Odd (Fintype.card K)) (non:1<Fintype.card K)
    (H:ℕ) (S:Finset (Freq K)) (k:ℕ→ℕ) (large:Tendsto k atTop atTop)
    (F:ℚ[X]) (model:Tendsto (fun n:ℕ=>(Real.sqrt (k n):ℂ)-((F.eval (n:ℚ):ℚ):ℂ)) atTop (𝓝 0))
    (y:K→ℤ) (integer:∀ x,mask (pattern S) x=(y x:ℂ)) (d:ℤ) (P:ℤ[X])
    (grid:∀ n:ℕ,((P.eval (n:ℤ):ℤ):ℚ)=(d:ℚ)*F.eval (n:ℚ)) :
    let R:=ZMod (Fintype.card K)
    ∀ᶠ n:ℕ in atTop,compatible K half H (k n) S →
      IsUnit ((d:R)*(2*(k n:R)+1)) →
      (d:R)*(2*(k n:R)+1)=2*((P.eval (n:ℤ):ℤ):R) ∨
      (d:R)*(2*(k n:R)+1)= -(2*((P.eval (n:ℤ):ℤ):R)) := by
  let R:=ZMod (Fintype.card K)
  filter_upwards [rational_grid_readout half odd H S k large F model y integer] with n obs hit unit
  apply cleared_sign S non y integer _ _ unit
  intro x
  obtain ⟨z,dv,eq,_⟩:=obs hit x
  have cast:((z:ℤ):R)+(k n:R)=0:=by
    have t:((z+(k n:ℤ):ℤ):R)=0:=(ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dv
    simpa only [Int.cast_add,Int.cast_natCast] using t
  let e:ℤ:=if x=0 then Fintype.card K else 0
  have ez:(e:R)=0:=by dsimp [e,R];split_ifs <;> simp
  have eq':(2:ℚ)*z=2*F.eval (n:ℚ)*y x+1-(e:ℚ):=by simpa [e] using eq
  have a:(2:ℚ)*d*z=2*((P.eval (n:ℤ):ℤ):ℚ)*y x+d*(1-(e:ℚ)):=by
    rw [grid];linear_combination (d:ℚ)*eq'
  have ai:2*d*z=2*P.eval (n:ℤ)*y x+d*(1-e):=by exact_mod_cast a
  have ar:=congrArg (Int.castRingHom R) ai
  simp only [map_mul,map_add,map_sub,map_ofNat,map_one] at ar
  change 2*(d:R)*(z:R)=2*((P.eval (n:ℤ):ℤ):R)*(y x:R)+(d:R)*(1-(e:R)) at ar
  rw [ez] at ar
  linear_combination -ar+2*(d:R)*cast

#print axioms integral_model_sign
end Green33PolynomialRigidity
