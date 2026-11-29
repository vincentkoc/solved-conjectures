import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-! Cubic unit residues at powers of three, including the singular lift. -/
namespace Arxiv.«2211.10788».QuinticIndex

private theorem square_one {x : ℤ} (unit : ¬(3:ℤ)∣x) : (3:ℤ)∣1-x^2 := by
  have nz : (x:ZMod 3)≠0 := fun h => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
  have all : ∀ z : ZMod 3, z≠0 → 1-z^2=0 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  exact all _ nz

private theorem cube_step {a x : ℤ} {k : ℕ} (unit : ¬(3:ℤ)∣x)
    (hit : (3:ℤ)^(k+2)∣x^3+a) :
    ∃ z : ℤ, ¬(3:ℤ)∣z ∧ (3:ℤ)^(k+3)∣z^3+a := by
  obtain ⟨j,hj⟩ := square_one unit
  obtain ⟨v,hv⟩ := hit
  let s : ℤ := 3^k
  let z := x-3*s*v
  refine ⟨z,?_,?_⟩
  · rintro ⟨b,hb⟩
    exact unit ⟨b+s*v,by dsimp [z] at hb; linarith only [hb]⟩
  · refine ⟨v*(j+x*s*v-s^2*v^2),?_⟩
    dsimp [z,s]
    simp only [pow_succ] at hv ⊢
    linear_combination hv + 9*(3:ℤ)^k*v*hj

/-- Every signed unit cube class modulo nine lifts through all powers of three. -/
theorem three_power_cube {a : ℤ} (base : a ≡ 1 [ZMOD 9] ∨ a ≡ -1 [ZMOD 9]) (e : ℕ) :
    ∃ x : ℤ, ¬(3:ℤ)∣x ∧ (3:ℤ)^e∣x^3+a := by
  have all (k : ℕ) : ∃ x : ℤ, ¬(3:ℤ)∣x ∧ (3:ℤ)^(k+2)∣x^3+a := by
    induction k with
    | zero =>
      rcases base with h|h
      · refine ⟨-1,by decide,?_⟩
        obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp h
        exact ⟨-v,by norm_num at hv ⊢; omega⟩
      · refine ⟨1,by decide,?_⟩
        obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp h
        exact ⟨-v,by norm_num at hv ⊢; omega⟩
    | succ k ih =>
      obtain ⟨x,hx,hit⟩ := ih
      exact cube_step hx hit
  obtain ⟨x,hx,hit⟩ := all e
  exact ⟨x,hx,(pow_dvd_pow (3:ℤ) (by omega : e≤e+2)).trans hit⟩

/-- A unit solution of the quintic modulo 27 forces its cubic constant
into one of the two unit cube classes modulo nine. -/
theorem three_necessary {a x : ℤ} (unit : ¬(3:ℤ)∣x)
    (hit : (27:ℤ)∣(x^3+a)*(x^2+x+1)) :
    a ≡ 1 [ZMOD 9] ∨ a ≡ -1 [ZMOD 9] := by
  have test : ∀ u v : ZMod 27, (ZMod.castHom (by decide : 3∣27) (ZMod 3) u)≠0 →
      (u^3+v)*(u^2+u+1)=0 →
      ZMod.castHom (by decide : 9∣27) (ZMod 9) v=1 ∨
      ZMod.castHom (by decide : 9∣27) (ZMod 9) v= -1 := by decide +kernel
  have nz : (x:ZMod 3)≠0 := fun eq => unit ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp eq)
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr hit
  push_cast at eq
  rcases test x a (by simpa using nz) eq with h|h
  · left
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    simpa using h
  · right
    apply (ZMod.intCast_eq_intCast_iff ..).mp
    simpa using h

#print axioms three_power_cube
#print axioms three_necessary
end Arxiv.«2211.10788».QuinticIndex
