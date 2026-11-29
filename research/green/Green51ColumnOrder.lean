import Green51ColumnMultiplicity

/-! # Affine symmetry orders from the multiplicities of the relation columns -/

open Green50Downsets Green51SimplexSection Green51SiteStabilizer Green51ColumnFibres
namespace Green51NineteenSymmetry
local notation "F" => ZMod 2
variable {n d : ℕ} (s : Fin n → Cube 12) (e : Cube d ≃ₗ[F] (augmented s).ker)

noncomputable def coordinates (i : Fin n) : Cube d := dualCoordinates d (column s e i)

/-- Permutations between repeated columns contribute their factorials once each. -/
theorem symmetry_count (o : Fin n) :
    Nat.card (group s) =
      Nat.card {u : Cube d ≃ₗ[F] Cube d // ∀ c,
        Fintype.card (Fibre (coordinates s e) c) =
        Fintype.card (Fibre (coordinates s e) (u c))} *
      ∏ c,(Fintype.card (Fibre (coordinates s e) c)).factorial := by
  classical
  let G := Cube d ≃ₗ[F] Cube d
  have : Finite G := Finite.of_injective (fun f : G => (f : Cube d → Cube d)) DFunLike.coe_injective
  let _ : Fintype G := Fintype.ofFinite G
  let a := coordinates s e
  let change := Equiv.prodCongr (columnChanges d) (Equiv.refl (Equiv.Perm (Fin n)))
  have eqv : {p : G × Equiv.Perm (Fin n) // ∀ i,column s e (p.2 i)=dualPerm p.1 (column s e i)} ≃
      {p : G × Equiv.Perm (Fin n) // ∀ i,a (p.2 i)=p.1 (a i)} := by
    apply Equiv.subtypeEquiv change
    intro p
    change (∀ i,column s e (p.2 i)=dualPerm p.1 (column s e i)) ↔
      ∀ i,dualCoordinates d (column s e (p.2 i))=
        columnChange p.1 (dualCoordinates d (column s e i))
    have move (i : Fin n) : columnChange p.1 (dualCoordinates d (column s e i)) =
        dualCoordinates d (dualPerm p.1 (column s e i)) := by
      simp only [columnChange,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
      rfl
    simp only [move,EmbeddingLike.apply_eq_iff_eq]
  exact (Nat.card_congr ((symmetryPairs s e o).symm.trans eqv)).trans
    (total a (fun g : G => g.toEquiv))

end Green51NineteenSymmetry
#print axioms Green51NineteenSymmetry.symmetry_count
