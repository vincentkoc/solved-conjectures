import HosoyaCyclotomicPowerAction
import HosoyaQuadraticPeriods
import HosoyaCyclotomicRadicalSquares

/-! Signs on the fourth root of unity and the quadratic Gauss period at eleven. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open HosoyaEvenRadicals OddHosoyaAction.QuadraticPeriod
noncomputable section
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem fourth_square {C : Type*} [Field C] [CharZero C] {i : C} (p : IsPrimitiveRoot i 4) :
    i^2= -1 := by
  have h4 := p.pow_eq_one
  have ne : i^2≠1 := fun eq => (by decide : ¬4∣2) (p.dvd_of_pow_eq_one 2 eq)
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp (show (i^2)^2=(1:C)^2 by simpa [←pow_mul] using h4)).resolve_left ne

theorem square_obstruction {E C : Type*} [Field E] [Field C] [CharZero C]
    (f : E →+* C) {g : C →+* C} (fix : ∀ x,g (f x)=f x) {c : E} {v : C}
    (nv : v≠0) (sqv : v^2=f c) (neg : g v= -v) : ¬∃ x : E,x^2=c := by
  rintro ⟨x,hx⟩
  have eq : (f x)^2=v^2 := by rw [←map_pow,hx,sqv]
  have same : g v=v := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with l|r
    · simpa only [←l] using fix x
    · have eq := fix x
      rwa [r,map_neg,neg_inj] at eq
  exact nv (by rw [neg] at same;linear_combination -same/2)

theorem period_signs {C : Type*} [Field C] [CharZero C] [Algebra ℚ C]
    {n a : ℕ} {g : Gal(C/ℚ)} (act : ∀ x : C,x^(220*n)=1 → g x=x^a)
    {i t : C} (pi : IsPrimitiveRoot i 4) (pt : IsPrimitiveRoot t 11) :
    (a ≡ 1 [MOD 4] → g i=i) ∧ (a ≡ 3 [MOD 4] → g i= -i) ∧
    (a ≡ 1 [MOD 11] → g (period 11 t)=period 11 t) ∧
    (a ≡ 10 [MOD 11] → g (period 11 t)= -period 11 t) := by
  have d4 : 4∣220*n := ⟨55*n,by ring⟩
  have d11 : 11∣220*n := ⟨20*n,by ring⟩
  refine ⟨fun h => by simpa using sublevel_action act (by decide) d4 h pi,?_,?_,?_⟩
  · intro h
    rw [sublevel_action act (by decide) d4 h pi,show (3:ℕ)=2+1 by decide,pow_succ,fourth_square pi,neg_one_mul]
  · intro h
    have eq := sublevel_action act (by decide) d11 h pt
    have e := map_period pt g.toRingHom (1 : (ZMod 11)ˣ) (by change g t=t^1;exact eq)
    change g (period 11 t)=(quadraticChar (ZMod 11) (1:ZMod 11):C)*period 11 t at e
    simpa using e
  · intro h
    have eq := sublevel_action act (by decide) d11 h pt
    have e := map_period pt g.toRingHom (-1 : (ZMod 11)ˣ) (by
      change g t=t^(((-1 : (ZMod 11)ˣ):ZMod 11).val)
      exact eq)
    change g (period 11 t)=(quadraticChar (ZMod 11) (-1:ZMod 11):C)*period 11 t at e
    simpa only [char11_neg_one,Int.cast_neg,Int.cast_one,neg_one_mul] using e

#print axioms period_signs
#print axioms square_obstruction
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
