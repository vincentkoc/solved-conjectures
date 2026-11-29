import Green53WideBasisBalls

/-! # Linear radius surplus and linear dimension of the uncovered flat -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles

local notation "F" => ZMod 2

theorem smaller_direction {n : ℕ} (W : Submodule F (Cube n)) {b : ℕ}
    (room : b ≤ Module.finrank F W) : ∃ H : Submodule F (Cube n), H ≤ W ∧ Module.finrank F H=b := by
  classical
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank (R:=F) (M:=W) room
  let L := Submodule.span F (Set.range v)
  refine ⟨L.map W.subtype,?_,?_⟩
  · rintro x ⟨y,_,rfl⟩
    exact y.property
  · rw [Submodule.finrank_map_subtype_eq]
    simpa [L] using finrank_span_eq_card hv

theorem wide_ball_dimensions {n K : ℕ} (bases : Fin K → Cube n ≃ₗ[F] Cube n)
    (P : Finset (Fin n)) (Q m b R : ℕ) (hq : 0<Q) (pinsize : P.card=8*(Q*m))
    (rad : 2*R ≤ n+2*(Q*m)) (span : n ≤ Q*(Q*m)) (budget : b+K+1 ≤ m)
    (room : K*P.card+b ≤ n)
    (indep : independent_readings (readings bases) (K*P.card+Q*m)) :
    ∃ H : Submodule F (Cube n), Module.finrank F H = b ∧
      ∀ centres : Fin K → Cube n, ∃ x : Cube n,
        ∀ h ∈ H, ∀ i, R < hammingDist (bases i (x+h)) (bases i (centres i)) := by
  classical
  obtain ⟨W,dim,avoid⟩ := wide_balls bases P (Q*m) R indep
  obtain ⟨H,le,hdim⟩ := smaller_direction W (b:=b) (by omega)
  refine ⟨H,hdim,avoid H le ?_⟩
  have cardH : Nat.card H=2^b := by rw [Module.natCard_eq_pow_finrank (K:=F),Nat.card_zmod,hdim]
  have pin : P.card ≤ n := by simpa using P.card_le_univ
  rw [cardH,pinsize]
  exact explicit_binomial_gap n R Q m b K hq (by omega) rad span budget

end Green53BasisHoles

#print axioms Green53BasisHoles.smaller_direction
#print axioms Green53BasisHoles.wide_ball_dimensions
