import SubprimeTwoRunSignatures
import SubprimeTwoRunCoprime

/-! Primitive positive representatives for the finite surviving eigendirections. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».TwoRun

def runFraction (n : ℕ) : Fraction := ⟨(-1)^n,2^n⟩
def reciprocalFraction (d : ℕ) : Fraction := ⟨1,d⟩

def exactBlock (n p q : ℕ) : ZPair :=
  blockZ (runFraction n) (reciprocalFraction p) (reciprocalFraction q)

def exactScale (n p q : ℕ) : ℤ :=
  scaleZ (runFraction n) (reciprocalFraction p) (reciprocalFraction q)

def fullMatrix (a : Tags) : ZPair := (exactBlock a.s a.u a.v).comp (exactBlock a.t a.p a.q)
def fullScale (a : Tags) : ℤ := exactScale a.s a.u a.v * exactScale a.t a.p a.q

def primitivePair (a : Tags) : ℕ × ℕ :=
  let x := (fullMatrix a).b.natAbs
  let y := (fullScale a - (fullMatrix a).a).natAbs
  let g := x.gcd y
  (x/g,y/g)

def inadmissible (a : Tags) : Bool :=
  let P := primitivePair a
  let L := fullMatrix a
  decide (P.1.Coprime P.2 ∧ 0 < P.1 ∧ L.b ≠ 0 ∧
    (fullScale a - L.a) * (P.1:ℤ) = L.b * (P.2:ℤ) ∧ (step^[a.t+a.s+4]) P ≠ P)

theorem finite_test : finiteSignatures.all inadmissible = true := by decide +kernel

theorem coprime_ratio {x y a b : ℕ} (hx : x.Coprime y) (ha : a.Coprime b) (hp : 0<a)
    (h : x*b = a*y) : x=a ∧ y=b := by
  have hxa : x ∣ a := hx.dvd_of_dvd_mul_right (h ▸ dvd_mul_right x b)
  have hax : a ∣ x := ha.dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right a y)
  have he := Nat.dvd_antisymm hxa hax
  subst x
  exact ⟨rfl,(Nat.eq_of_mul_eq_mul_left hp h).symm⟩

theorem finite_impossible (a : Tags) (ha : a ∈ finiteSignatures) (P : ℕ × ℕ)
    (hc : P.1.Coprime P.2)
    (hr : (fullScale a - (fullMatrix a).a) * (P.1:ℤ) = (fullMatrix a).b * (P.2:ℤ))
    (hp : (step^[a.t+a.s+4]) P = P) : False := by
  have h := List.all_eq_true.mp finite_test a ha
  obtain ⟨hm,hpos,hb,he,hn⟩ := of_decide_eq_true h
  have hs : (fullMatrix a).b * ((P.1:ℤ)*(primitivePair a).2-(primitivePair a).1*(P.2:ℤ)) = 0 := by
    linear_combination (primitivePair a).1 * hr - P.1 * he
  have hz := (mul_eq_zero.mp hs).resolve_left hb
  have eq : P.1*(primitivePair a).2 = (primitivePair a).1*P.2 := by
    exact_mod_cast sub_eq_zero.mp hz
  obtain ⟨h₁,h₂⟩ := coprime_ratio hc hm hpos eq
  exact hn (Prod.ext h₁ h₂ ▸ hp)

end Arxiv.«1207.5099».TwoRun

#print axioms Arxiv.«1207.5099».TwoRun.finite_impossible
