import HosoyaQuadraticCharacterPairs

/-! A unit that detects the p-adic valuation of every numerator simultaneously,
while fixing each prescribed class of modulus prime to p. -/
namespace Arxiv.«2211.10788».HosoyaCharacterWindows
open Finset PrimeObstruction

theorem valuation_unit {D p : ℕ} [NeZero D] (four : 4∣D) (hp : p.Prime) (odd : 2<p) :
    ∃ u : (ZMod D)ˣ,
      (∀ m : ℕ,m∣D → ¬p∣m → (u:ZMod D).val ≡ 1 [MOD m]) ∧
      ∀ b : ℕ,4*b∣D → unitSymbol (b:ℤ) u=(-1:ℤ)^(b.factorization p) := by
  let : Fact p.Prime := ⟨hp⟩
  have dn : D≠0 := NeZero.ne D
  have pd4 : ¬p∣4 := by
    rw [show 4=2*2 by decide,hp.dvd_mul];simp [Nat.not_dvd_of_pos_of_lt (by decide) odd]
  let c := ordCompl[p] D
  obtain ⟨r,cop,non⟩ := nonsquare_residue p hp (by omega)
  let w := Nat.chineseRemainder (Nat.coprime_ordCompl hp dn).symm 1 r
  let t := w.val
  have fix' (m : ℕ) (hd : m∣D) (np : ¬p∣m) : t ≡ 1 [MOD m] :=
    w.property.1.of_dvd (Nat.dvd_ordCompl_of_dvd_not_dvd hd np)
  have tp : t.Coprime p := (w.property.2.gcd_eq).trans cop
  have tc : t.Coprime c := w.property.1.gcd_eq.trans (by simp)
  have td : t.Coprime D := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self D p]
    exact (tp.pow_right _).mul_right tc
  let u := ZMod.unitOfCoprime t td
  have repr : (u:ZMod D).val ≡ t [MOD D] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp [u,ZMod.coe_unitOfCoprime]
  refine ⟨u,fun m hm np => (repr.of_dvd hm).trans (fix' m hm np),?_⟩
  intro b hb
  have bn : b≠0 := by rintro rfl;simp_all
  have ht4 : t % 4=1 := fix' 4 four pd4
  have htodd : Odd t := Nat.odd_iff.mpr (by omega)
  have pchar : jacobiSym (p:ℤ) t= -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (hp.odd_of_ne_two (by omega)) ht4,
      ←jacobiSym.legendreSym.to_jacobiSym]
    apply (legendreSym.eq_neg_one_iff p).mpr
    have e : (t:ZMod p)=r := (ZMod.natCast_eq_natCast_iff ..).mpr w.property.2
    simpa only [Int.cast_natCast,e] using non
  let c' := ordCompl[p] b
  have hcd : 4*c'∣D := (Nat.mul_dvd_mul_left 4 (Nat.ordCompl_dvd b p)).trans hb
  have cp : ¬p∣4*c' := hp.prime.not_dvd_mul pd4 (Nat.not_dvd_ordCompl hp bn)
  have cchar : jacobiSym (c':ℤ) t=1 := by
    have h := symbol_period (M:=4*c') (a:=(c':ℤ)) (by simp) htodd (by decide : Odd 1)
      (fix' _ hcd cp)
    simpa using h
  rw [symbol_at_unit (by simpa using hb) td]
  have e : (b:ℤ)=(p:ℤ)^(b.factorization p)*(c':ℤ) := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self b p).symm
  rw [e,jacobiSym.mul_left,jacobiSym.pow_left,pchar,cchar,mul_one]

#print axioms valuation_unit
end Arxiv.«2211.10788».HosoyaCharacterWindows
