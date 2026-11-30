import HosoyaQuadraticCharacterPairs
import Green47CharacterMajority

/-! A reduced prime progression detects a strict majority of any nonempty
finite set of signed nonsquares, including repeated square classes. -/

namespace Green47NonsquareProgressions

open Finset Arxiv.«2211.10788».PrimeObstruction Green47CharacterMajority

def modulus (D : Finset ℤ) := 4*∏ a ∈ D, a.natAbs

theorem modulus_pos {D : Finset ℤ} (ns : ∀ a∈D, ¬IsSquare a) : 0 < modulus D := by
  apply Nat.mul_pos (by decide)
  apply prod_pos
  intro a ha
  exact Int.natAbs_pos.mpr (fun eq => ns a ha (eq ▸ IsSquare.zero))

theorem divides {D : Finset ℤ} {a : ℤ} (ha : a∈D) : 4*a.natAbs ∣ modulus D :=
  Nat.mul_dvd_mul_left 4 (dvd_prod_of_mem _ ha)

theorem at_identity {M : ℕ} [NeZero M] {a : ℤ} (hd : 4*a.natAbs ∣ M) :
    unitSymbol a (1:(ZMod M)ˣ)=1 := by
  have h := symbol_mul hd (1:(ZMod M)ˣ) 1
  rw [one_mul] at h
  rcases symbol_sign hd (1:(ZMod M)ˣ) with h₁|h₁
  · exact h₁
  · rw [h₁] at h; norm_num at h

theorem on_class {M : ℕ} [NeZero M] {a : ℤ} (hd : 4*a.natAbs ∣ M)
    (u : (ZMod M)ˣ) {p : ℕ} (hr : p ≡ (u:ZMod M).val [MOD M]) :
    jacobiSym a p = unitSymbol a u := by
  have hp : p.Coprime M := hr.gcd_eq.trans (ZMod.val_coe_unit_coprime u)
  have eq : ZMod.unitOfCoprime p hp = u := by
    apply Units.ext
    simpa [ZMod.coe_unitOfCoprime] using (ZMod.natCast_eq_natCast_iff p (u:ZMod M).val M).mpr hr
  rw [←symbol_at_unit hd hp,eq]

theorem progression (D : Finset ℤ) (ne : D.Nonempty) (ns : ∀ a∈D, ¬IsSquare a) :
    ∃ M r : ℕ, 0 < M ∧ r.Coprime M ∧ ∃ B ⊆ D, D.card < 2*B.card ∧
      ∀ p : ℕ, p.Prime → p ≡ r [MOD M] → ∀ a∈B, ¬IsSquare (a:ZMod p) := by
  classical
  let M := modulus D
  let : NeZero M := ⟨(modulus_pos ns).ne'⟩
  obtain ⟨u,hu⟩ := majority (1:(ZMod M)ˣ) D ne (fun a => unitSymbol a)
    (fun a ha => sum_symbol_zero (divides ha) (ns a ha))
    (fun a ha => at_identity (divides ha)) (fun a ha u => symbol_sign (divides ha) u)
  refine ⟨M,(u:ZMod M).val,modulus_pos ns,ZMod.val_coe_unit_coprime u,
    D.filter (fun a => unitSymbol a u= -1),filter_subset _ _,hu,?_⟩
  intro p pp hp a ha
  let : Fact p.Prime := ⟨pp⟩
  obtain ⟨hD,sign⟩ := mem_filter.mp ha
  exact ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp ((on_class (divides hD) u hp).trans sign)

end Green47NonsquareProgressions

#print axioms Green47NonsquareProgressions.modulus
#print axioms Green47NonsquareProgressions.modulus_pos
#print axioms Green47NonsquareProgressions.divides
#print axioms Green47NonsquareProgressions.at_identity
#print axioms Green47NonsquareProgressions.on_class
#print axioms Green47NonsquareProgressions.progression
