import HosoyaInertPrimePowerSupport
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! The inert residue classes modulo five and the automatic fifth-power tests. -/
namespace Arxiv.«2211.10788».OddHosoyaAction.Inert
open PrimaryObstructions Polynomial DicksonDivisors
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem inert_classes {p : ℕ} [Fact p.Prime] (hp : 11<p) :
    ¬IsSquare (5:ZMod p) ↔ p%5=2 ∨ p%5=3 := by
  have sym := legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (q:=p) (by decide) (by omega)
  have tag : ∀ x : ZMod 5, ¬IsSquare x ↔ x.val=2 ∨ x.val=3 := by decide
  change ¬IsSquare ((5:ℕ):ZMod p) ↔ _
  rw [←legendreSym.eq_neg_one_iff' p (a:=5),sym,legendreSym.eq_neg_one_iff' 5,tag,ZMod.val_natCast]

theorem five_never_fails {p : ℕ} [Fact p.Prime] (hp : 11<p) (inert : ¬IsSquare (5:ZMod p)) (e : ℕ) :
    ¬fails (5^e) p := by
  have res := (inert_classes hp).mp inert
  have stop : ¬5∣period p := by
    intro dv
    have prod := dv.trans (Nat.lcm_dvd (dvd_mul_right (p-1) (p+1)) (dvd_mul_left (p+1) (p-1)))
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp prod with h|h <;> omega
  have n11 : (11:ZMod p)≠0 := fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<11) hp)
    ((ZMod.natCast_eq_zero_iff 11 p).mp h)
  intro bad
  obtain ⟨y,hy⟩ := image_stabilizes (r:=0) (e:=e) (by decide : Nat.Prime 5) (by simpa using stop) (27/11:ZMod p)
  apply bad.2
  refine ⟨y,?_⟩
  rw [hy]
  simp [D,dickson_one]
  field_simp

#print axioms inert_classes
#print axioms five_never_fails
end
end Arxiv.«2211.10788».OddHosoyaAction.Inert
