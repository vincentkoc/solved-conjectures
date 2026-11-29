import Green33DefectOneResidualMask
import Green33DefectOneTripleMarginal

/-! For the odd quotients of orders e and f dividing m and m+1,
the central moment gives (f-2)e ≤ m. Equality in the odd-m case
would be the impossible three-valued divisibility endpoint. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect
open scoped Classical
variable {E:Type} [AddCommGroup E] [Fintype E] [DecidableEq E]

theorem marginal_parameters (B:Mask E) (m f:ℕ) (large:3≤ m) (oe:Odd (Fintype.card E)) (of':Odd f)
    (mass:total B=(m+1:ℕ)) (pos:∀ z,0≤B.coeff z) (sym:∀ z,B.coeff (-z)=B.coeff z)
    (div:∀ z,(f:ℤ)∣B.coeff z) (L:ℤ)
    (law:B^2+push (doubling _) B=((2*(m+1):ℕ):Mask E)+(L:Mask E)*whole _):
    (Fintype.card E=m → f=1) ∧ (f=m+1 → Fintype.card E=1):=by
  let e:=Fintype.card E
  have ep:0<e:=Fintype.card_pos
  have eq:=residual_mass B (m+1) mass L law
  obtain ⟨bound,tight⟩:=marginal_moment B (m+1) f L oe mass sym pos div law
  push_cast at eq bound tight mass
  change L*(e:ℤ)=_ at eq
  have nonneg:(0:ℤ)≤e:=by positivity
  have cross:=mul_le_mul_of_nonneg_right bound nonneg
  have step:((f:ℤ)*e)*((m:ℤ)+1)≤(2*(e:ℤ)+m)*((m:ℤ)+1):=by nlinarith only [cross,eq]
  have lim:=le_of_mul_le_mul_right step (show 0<(m:ℤ)+1 by positivity)
  constructor
  · intro all
    change e=m at all
    rw [all] at lim eq
    have lo:0<(m:ℤ):=by exact_mod_cast (show 0< m by omega)
    have cap:(f:ℤ)≤3:=le_of_mul_le_mul_right (by linarith only [lim] : (f:ℤ)*m≤3*m) lo
    obtain ⟨i,hi⟩:=of'
    by_contra bad
    have three:f=3:=by omega
    have l:L=(m:ℤ)+1:=mul_right_cancel₀ lo.ne' (by nlinarith only [eq] : L*(m:ℤ)=((m:ℤ)+1)*m)
    rw [three] at tight
    norm_num only [Nat.cast_ofNat] at tight
    have ex:=tight (by linarith only [l])
    rw [l] at law
    exact triple_impossible B m large all oe mass ex.1 ex.2 law
  intro all
  change e=1
  rw [all,Nat.cast_add,Nat.cast_one] at lim
  by_contra neg
  have elo:(2:ℤ)≤e:=by exact_mod_cast (show 2≤e by omega)
  have mlo:(3:ℤ)≤ m:=by exact_mod_cast large
  nlinarith only [lim,mul_nonneg (sub_nonneg.mpr elo) (show 0≤(m:ℤ)-1 by omega),mlo]

#print axioms marginal_parameters
end
end Green33FiniteDefectOne
