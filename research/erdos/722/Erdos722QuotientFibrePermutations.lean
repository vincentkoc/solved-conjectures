import Erdos722RowGroupCentralizer

/-! # Independent permutations of the fibres of a submodule quotient -/
namespace Erdos722.MotionNormalizer
open Equiv Finset FourPoint ThreeColourRows
noncomputable section
variable {d : ℕ}
abbrev Over {A B : Type*} (q : A → B) := {b : Perm A // ∀ x,q (b x)=q x}
abbrev At {A B : Type*} (q : A → B) (z : B) := {x // q x=z}

private def assemble {A B : Type*} {q : A → B} (v : ∀ z, Perm (At q z)) : Perm A :=
  (sigmaFiberEquiv q).symm.trans ((sigmaCongrRight v).trans (sigmaFiberEquiv q))

private theorem assemble_apply {A B : Type*} {q : A → B} (v : ∀ z, Perm (At q z)) (z : B) (x : At q z) :
    assemble v x.1=(v z x).1 := by
  rcases x with ⟨x,rfl⟩
  rfl

def overCoordinates {A B : Type*} (q : A → B) : (∀ z,Perm (At q z)) ≃ Over q := by
  let pack (v : ∀ z,Perm (At q z)) : Over q := ⟨assemble v,fun x => (v (q x) ⟨x,rfl⟩).2⟩
  refine Equiv.ofBijective pack ⟨?_,?_⟩
  · intro v w eq
    funext z
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rw [←assemble_apply,←assemble_apply]
    exact Equiv.congr_fun (congrArg Subtype.val eq) x.1
  · rintro ⟨b,h⟩
    let v (z : B) : Perm (At q z) := b.subtypeEquiv (fun x => by
      change q x=z ↔ q (b x)=z
      rw [h])
    exact ⟨v,Subtype.ext (Equiv.ext fun x => assemble_apply v (q x) ⟨x,rfl⟩)⟩

theorem coset_iff (K : AxisSpace d) (x y : Cube d) : K.mkQ y=K.mkQ x ↔ x+y∈K := by
  change (Submodule.Quotient.mk y : Cube d ⧸ K)=Submodule.Quotient.mk x ↔ _
  rw [Submodule.Quotient.eq]
  have neg (x : Cube d) : -x=x := neg_eq_iff_add_eq_zero.mpr (by
    funext i; exact CharTwo.add_self_eq_zero (x i))
  rw [sub_eq_add_neg,neg,add_comm]

def quotientFibre (K : AxisSpace d) (z : Cube d ⧸ K) : K ≃ At K.mkQ z := by
  let x := Classical.choose (K.mkQ_surjective z)
  have hx : K.mkQ x=z := Classical.choose_spec (K.mkQ_surjective z)
  refine (Equiv.addRight x).subtypeEquiv (fun a => ?_)
  change a∈K ↔ K.mkQ (a+x)=z
  rw [map_add,hx]
  constructor
  · intro ha
    rw [show K.mkQ a=0 from (Submodule.Quotient.mk_eq_zero K).mpr ha,zero_add]
  · intro ha
    apply (Submodule.Quotient.mk_eq_zero K).mp
    exact add_right_cancel (ha.trans (zero_add z).symm)

theorem over_card (K : AxisSpace d) :
    Nat.card (Over K.mkQ)=(2^(dim K)).factorial^(2^(d-dim K)) := by
  classical
  let : Fintype (Cube d ⧸ K) := Fintype.ofFinite _
  let (z : Cube d ⧸ K) : Fintype (At K.mkQ z) := Fintype.ofFinite _
  have ck : Nat.card K=2^dim K := by
    simpa using Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=K)
  have qdim : Module.finrank (ZMod 2) (Cube d ⧸ K)+dim K=d := by
    simpa [Cube] using K.finrank_quotient_add_finrank
  have cq : Fintype.card (Cube d ⧸ K)=2^(d-dim K) := by
    rw [←Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K:=ZMod 2)]
    simp only [Nat.card_zmod]
    congr 1
    omega
  have cp (z : Cube d ⧸ K) : Nat.card (Perm (At K.mkQ z))=(2^(dim K)).factorial := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,←Nat.card_eq_fintype_card,
      ←Nat.card_congr (quotientFibre K z),ck]
  rw [←Nat.card_congr (overCoordinates K.mkQ),Nat.card_pi]
  simp only [cp,prod_const,card_univ,cq]

#print axioms overCoordinates
#print axioms over_card
end
end Erdos722.MotionNormalizer
