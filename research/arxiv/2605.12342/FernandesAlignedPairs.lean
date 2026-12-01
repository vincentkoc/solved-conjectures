import FernandesParityPatterns
import FernandesGenerationCriterion

/-! Exact number of sign-compatible pairs generating each symmetric-group projection. -/

set_option pp.fullNames true

namespace Arxiv.«2605.12342».GeneratingPairs

open Equiv.Perm

variable {G H : Type*} [Group G] [Group H]

def signature (χ : G →* ℤˣ) (p : GenPair G) := (χ p.val.1,χ p.val.2)

abbrev Aligned (χ : G →* ℤˣ) (ψ : H →* ℤˣ) :=
  {w : GenPair G × GenPair H // signature χ w.1=signature ψ w.2}

noncomputable def alignedEquiv (χ : G →* ℤˣ) (ψ : H →* ℤˣ)
    (hc : Function.Surjective χ) (hp : Function.Surjective ψ) :
    Pattern × (EvenOdd χ × EvenOdd ψ) ≃ Aligned χ ψ := by
  let f : Pattern × (EvenOdd χ × EvenOdd ψ) → Aligned χ ψ := fun w =>
    ⟨(assemble χ (w.1,w.2.1),assemble ψ (w.1,w.2.2)),
      (assemble_signs χ (w.1,w.2.1)).trans (assemble_signs ψ (w.1,w.2.2)).symm⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨t,a,b⟩ ⟨s,c,d⟩ he
    obtain h₁ := assemble_injective χ (congrArg (fun z : Aligned χ ψ => z.val.1) he)
    obtain h₂ := assemble_injective ψ (congrArg (fun z : Aligned χ ψ => z.val.2) he)
    change (t,a)=(s,c) at h₁
    change (t,b)=(s,d) at h₂
    cases h₁
    cases h₂
    rfl
  · rintro ⟨⟨p,q⟩,he⟩
    obtain ⟨⟨t,a⟩,rfl⟩ := assemble_surjective χ hc p
    obtain ⟨⟨s,b⟩,rfl⟩ := assemble_surjective ψ hp q
    have ht : t=s := signs_injective
      ((assemble_signs χ (t,a)).symm.trans (he.trans (assemble_signs ψ (s,b))))
    subst s
    exact ⟨(t,a,b),rfl⟩

theorem aligned_count [Finite G] [Finite H] (χ : G →* ℤˣ) (ψ : H →* ℤˣ)
    (hc : Function.Surjective χ) (hp : Function.Surjective ψ) :
    3*Nat.card (Aligned χ ψ)=Nat.card (GenPair G)*Nat.card (GenPair H) := by
  have hz := Nat.card_congr (alignedEquiv χ ψ hc hp)
  rw [Nat.card_prod,Nat.card_prod,show Nat.card Pattern=3 by simpa using Nat.card_congr patternIndex] at hz
  rw [← hz,← three_pattern_count χ hc,← three_pattern_count ψ hp]
  ring

abbrev Candidates (m n : ℕ) := {p : gammaSubgroup m n × gammaSubgroup m n //
  generates p.1.val.1 p.2.val.1 ∧ generates p.1.val.2 p.2.val.2}

def candidateEquiv (m n : ℕ) : Candidates m n ≃
    Aligned (sign : Sym m →* ℤˣ) (sign : Sym n →* ℤˣ) where
  toFun p := ⟨(⟨(p.val.1.val.1,p.val.2.val.1),p.property.1⟩,
    ⟨(p.val.1.val.2,p.val.2.val.2),p.property.2⟩),
    Prod.ext ((mem_equal_sign _).mp p.val.1.property) ((mem_equal_sign _).mp p.val.2.property)⟩
  invFun p := ⟨(⟨(p.val.1.val.1,p.val.2.val.1),(mem_equal_sign _).mpr (congrArg Prod.fst p.property)⟩,
    ⟨(p.val.1.val.2,p.val.2.val.2),(mem_equal_sign _).mpr (congrArg Prod.snd p.property)⟩),
    p.val.1.property,p.val.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem projected_count {m n : ℕ} (hm : 2≤ m) (hn : 2≤n) :
    3*Nat.card (Candidates m n)=Nat.card (GenPair (Sym m))*Nat.card (GenPair (Sym n)) := by
  let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [Nat.card_congr (candidateEquiv m n)]
  exact aligned_count sign sign (sign_surjective (Fin m)) (sign_surjective (Fin n))

def distinctPairEquiv {m n : ℕ} (hm : 5≤ m) (hn : 2≤n) (hlt : n< m) :
    GenPair (gammaSubgroup m n) ≃ Candidates m n where
  toFun p := ⟨p.val,(distinct_generation hm hn hlt _ _).mp p.property⟩
  invFun p := ⟨p.val,(distinct_generation hm hn hlt _ _).mpr p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem unequal_count {m n : ℕ} (hm : 5≤ m) (hn : 2≤n) (hlt : n< m) :
    3*Nat.card (GenPair (gammaSubgroup m n))=
      Nat.card (GenPair (Sym m))*Nat.card (GenPair (Sym n)) := by
  rw [Nat.card_congr (distinctPairEquiv hm hn hlt)]
  exact projected_count (by omega) hn

#print axioms Arxiv.«2605.12342».GeneratingPairs.projected_count
#print axioms Arxiv.«2605.12342».GeneratingPairs.unequal_count

end Arxiv.«2605.12342».GeneratingPairs
