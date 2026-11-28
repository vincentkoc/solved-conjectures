import Erdos722FixedBlockWeights

/-! # Fillings fixed by two translations and their local restrictions -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings FourSymbolTranslations
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def pairCount {d : ℕ} (M : Matching (Cube d)) (t u : Cube d → Fibre) :=
  Nat.card {a : AllFillings d // Preserves M t a ∧ Preserves M u a}

def localPair (t u : Assignment) := Nat.card {q : Quasigroup // fixedBy t q ∧ fixedBy u q}

theorem pair_product {d : ℕ} (M : Matching (Cube d)) (t u : Cube d → Fibre) :
    pairCount M t u=∏ B : (cubeRule d).blocks, localPair (localShift t B) (localShift u B) := by
  let e : {a : AllFillings d // Preserves M t a ∧ Preserves M u a} ≃
      (∀ B : (cubeRule d).blocks, {q : Quasigroup // fixedBy (localShift t B) q ∧ fixedBy (localShift u B) q}) :=
    { toFun := fun a B => ⟨a.val B,(preserves_iff_local M _ _).mp a.prop.1 B,
          (preserves_iff_local M _ _).mp a.prop.2 B⟩
      invFun := fun f => ⟨fun B => (f B).val,(preserves_iff_local M _ _).mpr (fun B => (f B).prop.1),
          (preserves_iff_local M _ _).mpr (fun B => (f B).prop.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [pairCount,Nat.card_congr e,Nat.card_pi]
  rfl

theorem pair_comm {d : ℕ} (M : Matching (Cube d)) (t u : Cube d → Fibre) :
    pairCount M t u=pairCount M u t :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_comm)

theorem pair_le_fixed {d : ℕ} (M : Matching (Cube d)) (t u : Cube d → Fibre) :
    pairCount M t u≤fixedCount M t :=
  Nat.card_le_card_of_injective (fun a => ⟨a.val,a.prop.1⟩) (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

theorem local_pair_le (t u : Assignment) : localPair t u≤Nat.card {q // fixedBy t q} :=
  Nat.card_le_card_of_injective (fun q => ⟨q.val,q.prop.1⟩) (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

theorem local_pair_le_right (t u : Assignment) : localPair t u≤Nat.card {q // fixedBy u q} :=
  Nat.card_le_card_of_injective (fun q => ⟨q.val,q.prop.2⟩) (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

/-- A factor of two on each selected block multiplies across the independent local choices. -/
theorem pair_amplification {d : ℕ} (M : Matching (Cube d)) (t u : Cube d → Fibre)
    (A : Finset (cubeRule d).blocks)
    (discount : ∀ B∈A, 2*localPair (localShift t B) (localShift u B)≤Nat.card {q // fixedBy (localShift t B) q}) :
    2^A.card*pairCount M t u≤fixedCount M t := by
  classical
  let f (B : (cubeRule d).blocks) := localPair (localShift t B) (localShift u B)
  let c (B : (cubeRule d).blocks) : ℕ := if B∈A then 2 else 1
  have prod : ∏ B, c B = 2^A.card := by
    have full : (cubeRule d).blocks.attach ∩ A=A := inter_eq_right.mpr (fun i _ => mem_attach _ i)
    simp [c,full]
  rw [pair_product,fixed_count_product,←prod,←prod_mul_distrib]
  apply prod_le_prod'
  intro B _
  change c B*f B≤_
  by_cases h : B∈A
  · simpa only [c,if_pos h] using discount B h
  · simp only [c,if_neg h,one_mul]
    exact local_pair_le ..

#print axioms pairCount
#print axioms localPair
#print axioms pair_product
#print axioms pair_comm
#print axioms pair_le_fixed
#print axioms local_pair_le
#print axioms local_pair_le_right
#print axioms pair_amplification
end
end Erdos722.PathTransport
