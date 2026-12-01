import Erdos722PencilSemilinearParameters
import Erdos722PencilTranslationParameters
import Erdos722PencilPoleParameters
import Erdos722ProjectiveAffinePart

/-! Exact counts with the tested pole free to move under the permutation. -/
namespace Erdos722.SublinePencils
open OnePoint Finset Matrix HoleGeometry FoldedSystems
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
noncomputable section

def sourceChange (g : GL (Fin 2) K) : Equiv.Perm (Equiv.Perm (OnePoint K)) where
  toFun u := (MulAction.toPerm g).trans u
  invFun u := (MulAction.toPerm g⁻¹).trans u
  left_inv u := Equiv.ext (fun p ↦ congrArg u (smul_inv_smul g p))
  right_inv u := Equiv.ext (fun p ↦ congrArg u (inv_smul_smul g p))

theorem source_pencil_iff (E : Subfield K) [Fintype E] (u : Equiv.Perm (OnePoint K))
    (t : OnePoint K) : sendsPencil E u t ↔ sendsPencil E (sourceChange (poleSection t) u) ∞ := by
  let g := poleSection t
  have g0 : g • (∞ : OnePoint K)=t := poleSection_apply t
  constructor
  · exact fun h ↦ sends_trans (sends_projective E g ∞) (show sendsPencil E u (g • ∞) from g0 ▸ h)
  · intro h
    have gi : g⁻¹ • t=∞ := inv_smul_eq_iff.mpr g0.symm
    have hh := sends_trans (sends_projective E g⁻¹ t)
      (show sendsPencil E (sourceChange g u) (g⁻¹ • t) from gi ▸ h)
    exact (sourceChange g).left_inv u ▸ hh

theorem one_pencil_count (E : Subfield K) [Fintype E] (ep : E≠⊤) (ec : 2<Fintype.card E)
    (t : OnePoint K) :
    Nat.card {u : Equiv.Perm (OnePoint K) // sendsPencil E u t} =
      (Fintype.card K+1)*Fintype.card K*Nat.card (E ≃+* E)*
        ∏ i : Fin (Module.finrank E K),(Fintype.card K-Fintype.card E^i.val) := by
  let P (u : Equiv.Perm (OnePoint K)) := sendsPencil E u ∞
  have post (u : Equiv.Perm (OnePoint K)) (g : GL (Fin 2) K) (hu : P u) :
      P (u.trans (MulAction.toPerm g)) := sends_trans hu (sends_projective E g _)
  obtain ⟨c,c0,c1⟩ := third_of_card ec 0 1
  have chart (f : Equiv.Perm K) : P (extendAffine f) ↔ preservesLines E f := lift_iff_lines E f
  rw [Nat.card_congr (Equiv.subtypeEquiv (q:=P) (sourceChange (poleSection t)) (fun u ↦ source_pencil_iff E u t))]
  change Nat.card {u // P u}=_
  rw [←Nat.card_congr (Equiv.ofBijective _ (pole_parameters_bijective P post)),Nat.card_prod,
    Nat.card_congr (Equiv.subtypeEquivRight chart),
    ←Nat.card_congr (Equiv.ofBijective _ (translated_origin_bijective ep c c0 c1)),Nat.card_prod,
    origin_count ep]
  simp only [Nat.card_eq_fintype_card (α:=K),Nat.card_eq_fintype_card (α:=OnePoint K),
    show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option]
  ring

theorem projective_semilinear_count :
    Nat.card {u : Equiv.Perm (OnePoint K) // projectiveSemilinear u} =
      (Fintype.card K+1)*Fintype.card K*(Fintype.card K-1)*Nat.card (K ≃+* K) := by
  have chart (f : Equiv.Perm K) : projectiveSemilinear (extendAffine f) ↔ semiaffine f := projective_affine_chart f
  rw [←Nat.card_congr (Equiv.ofBijective _ (pole_parameters_bijective _ (fun _ g ↦ projective_post g))),
    Nat.card_prod,Nat.card_congr (Equiv.subtypeEquivRight chart),
    ←Nat.card_congr (Equiv.ofBijective _ (semi_parameters_bijective (K:=K))),Nat.card_prod,Nat.card_prod,
    Nat.card_units,Nat.card_eq_fintype_card (α:=K),Nat.card_eq_fintype_card (α:=OnePoint K),
    show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option]
  ring

theorem two_pencil_count (E F : Subfield K) [Fintype E] [Fintype F]
    (ep : E≠⊤) (fp : F≠⊤) (ec : 2<Fintype.card E) (fc : 2<Fintype.card F)
    {t s : OnePoint K} (ts : t≠s) :
    Nat.card {u : Equiv.Perm (OnePoint K) // sendsPencil E u t ∧ sendsPencil F u s} =
      (Fintype.card K+1)*Fintype.card K*(Fintype.card K-1)*Nat.card (K ≃+* K) :=
  (Nat.card_congr (Equiv.subtypeEquivRight (fun u ↦ two_pencils_iff E F ep fp ec fc ts u))).trans
    projective_semilinear_count

#print axioms sourceChange
#print axioms source_pencil_iff
#print axioms one_pencil_count
#print axioms projective_semilinear_count
#print axioms two_pencil_count
end
end Erdos722.SublinePencils
