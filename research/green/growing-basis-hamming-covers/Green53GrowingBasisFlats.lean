import Green53CommonPinConcentration
import Green53LogarithmicSamplingGain
import Green53WideBallDimensions
import Green53CovectorTransport

/-! # A predetermined block of coordinates for a growing collection of bases -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53GrowingBasisCovers
local notation "F" => ZMod 2

theorem fixed_pins_flat {n K : ℕ} (bases : Fin K → Frame n) (P : Finset (Fin n))
    (Q m b R : ℕ) (hq : 0<Q) (size : P.card=8*(Q*m)) (rad : 2*R≤n+2*(Q*m))
    (span : n≤Q*(Q*m)) (budget : K*2^b<2^m) (room : K*P.card+b≤n)
    (free : relative_independence (readings bases) (pins P) (Q*m)) :
    ∃ H : Submodule F (Cube n), Module.finrank F H=b ∧ ∀ centres : Fin K → Cube n,
      ∃ x : Cube n, ∀ h∈H, ∀ i, R<hammingDist (bases i (x+h)) (bases i (centres i)) := by
  classical
  let a := readings bases
  let S : Finset (Fin K × Fin n) := pins P
  let W := (coordinate_map a S).ker
  have sc : S.card=K*P.card := by simp [S,pins]
  have rank := rank_budget a S (relative_onto a S S (Q*m) free (by simp))
  have have_room : b≤Module.finrank F W := by dsimp [W]; omega
  obtain ⟨H,le,dim⟩ := smaller_direction W have_room
  have ch : Nat.card H=2^b := by rw [Module.natCard_eq_pow_finrank (K:=F),Nat.card_zmod,dim]
  refine ⟨H,dim,fun centres => ?_⟩
  let c (z : Fin K × Fin n) := bases z.1 (centres z.1) z.2
  have first : 8*(Q*m)≤n := by simpa only [←size,Fintype.card_fin] using P.card_le_univ
  obtain ⟨x,hx⟩ := pinned_translates a S (unpinned P) (fun z => c z+1) c
    (n-R) (Q*m) (n-P.card) (separate_rows P) (fun i => by simp [unpinned,Finset.card_compl])
    free H le (by rw [ch,size]; exact log_budget_gap n R Q m b K hq first rad span budget)
  refine ⟨x,fun h hh i => ?_⟩
  have z := hx h hh
  have h₁ := outside_count bases P (fun i => bases i (centres i)) (x+h) z.1 i
  have h₂ := z.2 i
  change (agreeing_bits (readings bases) (unpinned P i) (fun z => bases z.1 (centres z.1) z.2) (x+h)).card < n-R at h₂
  omega

end Green53GrowingBasisCovers

#print axioms Green53GrowingBasisCovers.fixed_pins_flat
