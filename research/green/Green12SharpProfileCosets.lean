import Green12CanonicalProfileThreshold
import Green12LadderSpanningPath
import Green12TernaryClosureProfiles

/-! # Equality in the unrestricted profile inequality -/

namespace Green12SharpProfileCosets

open Finset Green12RootedStarEmbedding Green12CommonProfileMass Green12PuncturedStarFibres
open Green12PuncturedStarCount Green12CanonicalProfileThreshold Green12TernaryClosureProfiles

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G)

theorem defect_pos (nc : ¬Closed A) : 0 < defect A := by
  obtain ⟨d,hr,hl⟩ := partial_shift A nc
  let r := (common A d).card
  have lt : r^5 < r^3*A.card^2 := calc
    r^5 = r^3*r^2 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hl (by decide)) (pow_pos hr 3)
  exact lt_of_lt_of_le (Nat.sub_pos_of_lt lt)
    (single_le_sum (f:=fun z => (common A z).card^3*A.card^2-(common A z).card^5)
      (fun _ _ => Nat.zero_le _) (mem_univ d))

theorem strict (hn : A.Nonempty) (nc : ¬Closed A) :
    Fintype.card G*A.card^17 < (tuples A).card*(realized A).card^4 := by
  obtain ⟨a,ha⟩ := hn
  have hD : 0 < (realized A).card := card_pos.mpr ⟨_,mem_image_of_mem (Green12CommonProfileMass.profile A)
    (mem_univ (fun _ : Fin 3 => (⟨a,ha⟩ : A)))⟩
  have pos := Nat.mul_pos (Nat.mul_pos (Fintype.card_pos (α:=G)) (defect_pos A nc)) (pow_pos hD 4)
  have h := Green12PuncturedStarCount.profile A
  omega

theorem equality_iff (hn : A.Nonempty) :
    (tuples A).card*(realized A).card^4 = Fintype.card G*A.card^17 ↔
      ∃ u : G, ∃ H : AddSubgroup G, ∀ x, x ∈ A ↔ x-u ∈ H := by
  rw [← coset_iff A hn]
  constructor
  · intro eq
    by_contra nc
    exact (strict A hn nc).ne' eq
  · intro hc
    apply le_antisymm _ (integral_profile A)
    calc
      _ ≤ (Fintype.card G*A.card^9)*(A.card^2)^4 :=
        Nat.mul_le_mul (Green12LadderSpanningPath.upper A) (Nat.pow_le_pow_left (small_profile A hn hc) 4)
      _ = _ := by ring

theorem counts_on_coset (hn : A.Nonempty) (hc : Closed A) :
    (tuples A).card=Fintype.card G*A.card^9 ∧ (realized A).card=A.card^2 := by
  have heq := (equality_iff A hn).mpr ((coset_iff A hn).mp hc)
  have hs := small_profile A hn hc
  have ht := Green12LadderSpanningPath.upper A
  have a : 0 < A.card := card_pos.mpr hn
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have eq : (tuples A).card*(realized A).card^4=(Fintype.card G*A.card^9)*(A.card^2)^4 := by
    rw [heq]; ring
  constructor
  · apply le_antisymm ht
    by_contra! lt
    have bad := calc
      (tuples A).card*(realized A).card^4 ≤ (tuples A).card*(A.card^2)^4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs 4)
      _ < (Fintype.card G*A.card^9)*(A.card^2)^4 :=
        Nat.mul_lt_mul_of_pos_right lt (by positivity)
    exact bad.ne eq
  · apply le_antisymm hs
    by_contra! lt
    have bad := calc
      (tuples A).card*(realized A).card^4 ≤ (Fintype.card G*A.card^9)*(realized A).card^4 :=
        Nat.mul_le_mul_right _ ht
      _ < (Fintype.card G*A.card^9)*(A.card^2)^4 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lt (by decide)) (by positivity)
    exact bad.ne eq

end Green12SharpProfileCosets

#print axioms Green12SharpProfileCosets.defect_pos
#print axioms Green12SharpProfileCosets.strict
#print axioms Green12SharpProfileCosets.equality_iff
#print axioms Green12SharpProfileCosets.counts_on_coset
