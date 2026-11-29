import CunninghamSeriesIndexTailBound

/-! Convert counts on dyadic intervals directly to a reciprocal square-band bound. -/
namespace CunninghamChain.SeriesDeficit
open Finset Real
open scoped Classical

theorem square_band_of_dyadic {k : ℕ} (hk : 2 ≤ k) (Q : Finset ℕ)
    (band : ∀ p∈Q,k<p ∧ p ≤ k^2) {ε : ℝ} (ep : 0 ≤ ε)
    (cnt : ∀ a≥k,((Q.filter (fun p => a<p ∧ p ≤ 2*a)).card:ℝ)*log k ≤ ε*a) :
    (∑ p∈Q,(p:ℝ)⁻¹) ≤ 4*(3*ε)/log 2 := by
  apply square_window_mass hk Q band (by positivity)
  have lp := log_nonneg (by exact_mod_cast (show 1 ≤ k by omega) : (1:ℝ) ≤ k)
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro kx
    by_cases short : x ≤ 2*k
    · have sub : Q.filter (· ≤ x)⊆Q.filter (fun p => k<p ∧ p ≤ 2*k) := by
        intro p hp
        obtain ⟨q,px⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨q,(band p q).1,px.trans short⟩
      have b := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) lp).trans (cnt k le_rfl)
      have comp := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr kx : (k:ℝ) ≤ x) ep
      linarith only [b,comp,mul_nonneg ep (Nat.cast_nonneg (α:=ℝ) x)]
    · let a := (x+1)/2
      have lo : k ≤ a := by dsimp [a];omega
      have ax : a<x := by dsimp [a];omega
      have cap : x ≤ 2*a := by dsimp [a];omega
      have size : (4:ℝ)*a ≤ 3*x := by exact_mod_cast (show 4*a ≤ 3*x by dsimp [a];omega)
      let L := Q.filter (· ≤ a)
      let H := Q.filter (fun p => a<p ∧ p ≤ 2*a)
      have sub : Q.filter (· ≤ x)⊆L∪H := by
        intro p hp
        obtain ⟨q,px⟩ := mem_filter.mp hp
        by_cases pa : p ≤ a
        · exact mem_union_left _ (mem_filter.mpr ⟨q,pa⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨q,by omega,px.trans cap⟩)
      have num : ((Q.filter (· ≤ x)).card:ℝ) ≤ L.card+H.card := by
        exact_mod_cast (card_le_card sub).trans (card_union_le L H)
      have lc := ih a ax lo
      have hc := cnt a lo
      change (L.card:ℝ)*log k ≤ 3*ε*a at lc
      change (H.card:ℝ)*log k ≤ ε*a at hc
      linarith only [mul_le_mul_of_nonneg_right num lp,lc,hc,mul_le_mul_of_nonneg_left size ep]

#print axioms square_band_of_dyadic
end CunninghamChain.SeriesDeficit
