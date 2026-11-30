import Green32ShortRatioCatalogue

/-! # Intersection of an affine modular line with an integer square window -/

namespace Green32AffineWindowOverlap

open Finset Green32ModularShortLines Green32GapWindowCells Green32ShortRatioCatalogue

def block (s : ℕ) (u : Point) : ℕ × ℕ :=
  (u.1.toNat/(s+1),u.2.toNat/(s+1))

theorem block_bounds (s : ℕ) {u : ℤ} (pos : 0 ≤ u) :
    let j := u.toNat/(s+1)
    ((j*(s+1):ℕ):ℤ) ≤ u ∧ u ≤ ((j*(s+1):ℕ):ℤ)+s := by
  intro j
  have h : (u.toNat:ℤ) = u := Int.toNat_of_nonneg pos
  have decomp := Nat.mod_add_div u.toNat (s+1)
  have rem : u.toNat%(s+1) ≤ s := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have e : u.toNat%(s+1)+j*(s+1)=u.toNat := by simpa [j,Nat.mul_comm] using decomp
  generalize u.toNat%(s+1)=v at e rem
  omega

theorem count_window {p L s D : ℕ} [Fact p.Prime] {r t : ZMod p} (S : Finset Point)
    (inside : ∀ u ∈ S, box 0 0 L u) (on : ∀ u ∈ S, onLine p r t u)
    (small : 2*s^2 < p) (cut : D<p) (outside : r∉ratios p D) :
    S.card ≤ (L/(s+1)+1)^2*(s/(D+1)+1) := by
  let B := range (L/(s+1)+1)
  have sent : (S : Set Point).MapsTo (block s) (B ×ˢ B : Finset (ℕ × ℕ)) := by
    intro u hu
    have h := inside u hu
    have bound {v : ℤ} (e : v ≤ (L:ℤ)) : v.toNat/(s+1) ∈ B := by
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : v.toNat ≤ L)))
    exact mem_product.mpr ⟨bound (by simpa using h.1.2),bound (by simpa using h.2.2)⟩
  rw [card_eq_sum_card_fiberwise sent]
  calc
    _ ≤ ∑ _j ∈ B ×ˢ B,(s/(D+1)+1) := by
      apply sum_le_sum
      intro j hj
      apply cell (t := t) _ (a := ((j.1*(s+1):ℕ):ℤ)) (b := ((j.2*(s+1):ℕ):ℤ)) _ _ small cut outside
      · intro u hu
        obtain ⟨us,eq⟩ := mem_filter.mp hu
        have inb := inside u us
        have hx := block_bounds s inb.1.1
        have hy := block_bounds s inb.2.1
        have ex := congrArg Prod.fst eq
        have ey := congrArg Prod.snd eq
        change u.1.toNat/(s+1)=j.1 at ex
        change u.2.toNat/(s+1)=j.2 at ey
        dsimp only at hx hy
        exact ⟨ex ▸ hx,ey ▸ hy⟩
      · intro u hu
        exact on u (mem_filter.mp hu).1
    _ = _ := by simp [B,pow_two,mul_assoc]

end Green32AffineWindowOverlap

#print axioms Green32AffineWindowOverlap.count_window
