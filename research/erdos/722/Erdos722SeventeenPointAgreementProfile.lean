import Erdos722BinaryAgreementOrders

/-! Explicit agreement counts on the seventeen-point binary projective
line. The three large bins are independent of the target order. -/
namespace Erdos722.EmbeddingAgreements
open OnePoint SublinePencils SublineEmbeddings
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [CharP K 2]

def upperSeventeenProfile (j : ℕ) : ℕ :=
  if j=3 then 1360 else if j=5 then 68 else if j=17 then 1 else 0

theorem seventeen_large_bins (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (sk : Fintype.card K=16) (se : Nat.card E=4) {t s : OnePoint K} (ts : t≠s)
    (u : OnePoint K ↪ OnePoint L) (hu : mapsPencil E F u t ∧ mapsPencil E F u s)
    {j : ℕ} (hj : 2<j) : neighbors E E F F u t s j=upperSeventeenProfile j := by
  obtain ⟨bp,tp,ib,ie,it,all⟩ := binary_agreement_indices E sk se
  have ep : E≠⊤ := fun h ↦ by rw [h,tp] at se;contradiction
  have ec : 2<Fintype.card E := by rw [←Nat.card_eq_fintype_card,se];decide
  have big := geometric_neighbor_formula E E F F ep ep ec ec ts u hu
  by_cases a : j=3
  · subst j
    have b := big ⊥
    rw [sk,bp,ib] at b
    change neighbors E E F F u t s 3*1=680*2 at b
    simpa [upperSeventeenProfile] using b
  by_cases b : j=5
  · subst j
    have c := big E
    rw [sk,se,ie] at c
    change neighbors E E F F u t s 5*10=680*1 at c
    change neighbors E E F F u t s 5=68
    omega
  by_cases c : j=17
  · subst j
    have d := big ⊤
    rw [sk,tp,it] at d
    change neighbors E E F F u t s 17*680=680*1 at d
    change neighbors E E F F u t s 17=1
    omega
  rw [upperSeventeenProfile,if_neg a,if_neg b,if_neg c]
  apply impossible_neighbor_order E E F F t s u ep ep ec ec ts hu hj
  intro U
  rcases all U with rfl|rfl|rfl
  · omega
  · omega
  · omega

#print axioms upperSeventeenProfile
#print axioms seventeen_large_bins
end Erdos722.EmbeddingAgreements
