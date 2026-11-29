import Erdos722QuotientAxisProfiles

/-! # Exact multiplicity of each common-core and quotient-axis profile -/
namespace Erdos722.SlopeCensus
open Module Finset ThreeColourRows
noncomputable section

variable {d : ℕ}

instance finiteSpaces {X : Type*} [AddCommGroup X] [Module F X] [Finite X] : Finite (Submodule F X) :=
  Finite.of_injective (fun U : Submodule F X => (U:Set X)) SetLike.coe_injective

instance (K : AxisSpace d) : Finite (Plane d ⧸ K) := Finite.of_surjective _ K.mkQ_surjective

def profileFibre (k a b c h : ℕ) : {z : Coordinates d // key z=(k,a,b,c,h)} ≃
    ((K : Grass (Plane d) k) × {t : DisjointTriples (Plane d ⧸ K.1) // axisKey t=(a,b,c,h)}) where
  toFun z := ⟨⟨z.1.1,congrArg Prod.fst z.2⟩,z.1.2,congrArg Prod.snd z.2⟩
  invFun z := ⟨⟨z.1.1,z.2.1⟩,Prod.ext z.1.2 z.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def multiplicity (d : ℕ) (q : Key) :=
  let (k,a,b,c,h) := q
  gauss d k * stratumCount (d-k) a b c h

theorem key_card (q : Key) : Nat.card {z : Coordinates d // key z=q}=multiplicity d q := by
  classical
  obtain ⟨k,a,b,c,h⟩ := q
  let := Fintype.ofFinite (Grass (Plane d) k)
  have term (K : Grass (Plane d) k) : Nat.card {t : DisjointTriples (Plane d ⧸ K.1) // axisKey t=(a,b,c,h)} =
      stratumCount (d-k) a b c h := by
    rw [Nat.card_congr (axisStratumEquiv ..),triple_card]
    have rank := Submodule.finrank_quotient_add_finrank K.1
    rw [K.2, show finrank F (Plane d)=d from finrank_fin_fun F] at rank
    rw [show finrank F (Plane d ⧸ K.1)=d-k by omega]
  rw [Nat.card_congr (profileFibre k a b c h),Nat.card_sigma]
  simp only [term,sum_const,card_univ,smul_eq_mul,←Nat.card_eq_fintype_card,grass_card,Plane,finrank_fin_fun]
  rfl

theorem key_bounds (z : Coordinates d) {k a b c h : ℕ} (hq : key z=(k,a,b,c,h)) :
    k≤d ∧ a≤d ∧ b≤d ∧ c≤d ∧ h≤d := by
  have e : dim z.1=k := congrArg Prod.fst hq
  have kt : dim z.1≤d := by simpa [dim,Plane,FourPoint.Cube] using z.1.finrank_le
  have ax := axisKey_bounds z.2 (show axisKey z.2=(a,b,c,h) from congrArg Prod.snd hq)
  have rank := Submodule.finrank_quotient_add_finrank z.1
  change finrank F (Plane d ⧸ z.1)+dim z.1=finrank F (Plane d) at rank
  rw [show finrank F (Plane d)=d from finrank_fin_fun F] at rank
  omega

#print axioms key_card
#print axioms key_bounds
end
end Erdos722.SlopeCensus
