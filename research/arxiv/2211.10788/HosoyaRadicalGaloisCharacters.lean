import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! Galois characters attached to a chosen radical and descent of their products. -/
namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
noncomputable section
variable {E L : Type*} [Field E] [Field L] [Algebra E L]

theorem fixed_root_of_unity {n : ℕ} [NeZero n] {ζ : E} (prim : IsPrimitiveRoot ζ n)
    {x : L} (hx : x^n=1) (g : Gal(L/E)) : g x=x := by
  obtain ⟨i,_,eq⟩ := (prim.map_of_injective (algebraMap E L).injective).eq_pow_of_pow_eq_one hx
  rw [←eq,map_pow,g.commutes]

def radicalCharacter {n : ℕ} [NeZero n] {ζ b : E} (prim : IsPrimitiveRoot ζ n)
    {r : L} (nr : r≠0) (hr : r^n=algebraMap E L b) : Gal(L/E) →* L where
  toFun g := g r/r
  map_one' := div_self nr
  map_mul' g h := by
    have root : (h r/r)^n=1 := by
      rw [div_pow,←map_pow,hr,h.commutes,div_self]
      rw [←hr];exact pow_ne_zero _ nr
    have fixed := fixed_root_of_unity prim root g
    change g (h r)/r = g r/r*(h r/r)
    have eq := congrArg (fun x : L => x*g r) fixed
    rw [map_div₀,div_mul_cancel₀ _ (by simpa only [map_zero] using g.injective.ne nr)] at eq
    rw [eq]
    ring

theorem character_power {n : ℕ} [NeZero n] {ζ b : E} (prim : IsPrimitiveRoot ζ n)
    {r : L} (nr : r≠0) (hr : r^n=algebraMap E L b) (g : Gal(L/E)) :
    (radicalCharacter prim nr hr g)^n=1 := by
  change (g r/r)^n=1
  rw [div_pow,←map_pow,hr,g.commutes,div_self]
  rw [←hr];exact pow_ne_zero _ nr

theorem fixed_iff_radical_power {n : ℕ} [NeZero n] [FiniteDimensional E L] [IsGalois E L]
    {ζ a : E} (prim : IsPrimitiveRoot ζ n) {w : L} (nw : w≠0)
    (hw : w^n=algebraMap E L a) : (∀ g : Gal(L/E),g w=w) ↔ ∃ y : E,y^n=a := by
  constructor
  · intro fixed
    obtain ⟨y,hy⟩ := IntermediateField.mem_bot.mp ((IsGalois.mem_bot_iff_fixed _).mpr fixed)
    exact ⟨y,(algebraMap E L).injective (by rw [map_pow,hy,hw])⟩
  · rintro ⟨y,hy⟩ g
    have p : w^n=(algebraMap E L y)^n := by rw [hw,←hy,map_pow]
    have ny : algebraMap E L y≠0 := by
      intro h
      rw [h,zero_pow (NeZero.ne n)] at p
      exact pow_ne_zero n nw p
    have root : (w/algebraMap E L y)^n=1 := by rw [div_pow,p,div_self (pow_ne_zero _ ny)]
    have e := fixed_root_of_unity prim root g
    rwa [map_div₀,g.commutes,div_left_inj' ny] at e

#print axioms radicalCharacter
#print axioms fixed_iff_radical_power
end
end Arxiv.«2211.10788».HosoyaRadicalDegrees
