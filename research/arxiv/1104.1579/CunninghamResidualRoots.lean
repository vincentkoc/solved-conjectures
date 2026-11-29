import CunninghamResidualProgression

/-! The two prefixes share their prime seed. Away from that seed there
are at most two forbidden nonzero residues per additional depth. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset
open scoped Classical
noncomputable section

def blocked (n q : ℕ) : Finset (ZMod q) :=
  if h : q.Prime then
    letI : Fact q.Prime := ⟨h⟩
    let f := (range n).image (fun i => ((2:ZMod q)^(i+1))⁻¹-1)
    let g := (range n).image (fun i => 1-((2:ZMod q)^(i+1))⁻¹)
    (f ∪ g).erase 0
  else ∅

theorem blocked_card (n q : ℕ) (h : q.Prime) : (blocked n q).card ≤ 2*n := by
  classical
  let : Fact q.Prime := ⟨h⟩
  rw [blocked,dif_pos h]
  apply (card_le_card (erase_subset ..)).trans
  exact (card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans_eq (by simp;omega))

theorem blocked_units (n q : ℕ) (h : q.Prime) : ∀ b∈blocked n q, IsUnit b := by
  let : Fact q.Prime := ⟨h⟩
  intro b hb
  rw [blocked,dif_pos h] at hb
  exact isUnit_iff_ne_zero.mpr (mem_erase.mp hb).1

theorem blocked_of_dvd (n : ℕ) {q p : ℕ} (qp : q.Prime) (odd : 2 < q)
    (pp : p.Prime) (ne : q ≠ p) (div : q ∣ residual (n+1) p) : (p : ZMod q) ∈ blocked n q := by
  classical
  let : Fact q.Prime := ⟨qp⟩
  have raw : q ∣ prefixProduct (n+1) p :=
    div.trans (Nat.div_dvd_of_dvd (fixed_dvd (n+1) pp.pos))
  obtain ⟨i,hi,hit⟩ := (qp.prime.dvd_finsetProd_iff _).mp raw
  have lt : i < n+1 := mem_range.mp hi
  have non : (p : ZMod q) ≠ 0 := by
    intro z
    exact ne ((Nat.prime_dvd_prime_iff_eq qp pp).mp ((ZMod.natCast_eq_zero_iff ..).mp z))
  rw [blocked,dif_pos qp]
  apply mem_erase.mpr ⟨non,?_⟩
  cases i with
  | zero =>
    have d : q ∣ p := (qp.dvd_mul.mp hit).elim (fun h => h) (fun h => h)
    exact (ne ((Nat.prime_dvd_prime_iff_eq qp pp).mp d)).elim
  | succ i =>
    have member : i ∈ range n := mem_range.mpr (by omega)
    have two : (2:ZMod q) ≠ 0 := by
      change ((2:ℕ) : ZMod q) ≠ 0
      exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) odd ((ZMod.natCast_eq_zero_iff ..).mp h)
    have nz : (2:ZMod q)^(i+1) ≠ 0 := pow_ne_zero _ two
    rcases qp.dvd_mul.mp hit with f|g
    · apply mem_union_left
      apply mem_image.mpr ⟨i,member,?_⟩
      have z := (ZMod.natCast_eq_zero_iff ..).mpr f
      rw [first_mod] at z
      field_simp [nz]
      linear_combination -z
    · apply mem_union_right
      apply mem_image.mpr ⟨i,member,?_⟩
      have z := (ZMod.natCast_eq_zero_iff ..).mpr g
      rw [second_mod pp.pos] at z
      field_simp [nz]
      linear_combination -z

#print axioms blocked_card
#print axioms blocked_units
#print axioms blocked_of_dvd
end
end CunninghamChain.PairedFixedDivisor
