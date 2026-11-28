import Erdos722TypicalUnrestrictedFillings

/-! # Every admissible filling in the path family has the stated binary rank -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def design (d : ℕ) (hd : 3≤d) (a : AllFillings d) := labelledBlocks d (system d hd a)

theorem design_rank (d : ℕ) (hd : 3≤d) (a : AllFillings d) :
    (design d hd a).IsBlockDesign 3 4 ∧
      (binaryIncidence (design d hd a)).rank+(d+1)=4*2^d := by
  have c : Compatible (cubeRule d) (edgeMatching 0 (rigidWord d (by omega))) (system d hd a) := by
    rw [rigidWord_matching]
    exact full_compatible d (pathArray d hd) a
  exact arbitrary_filling_rank d (rigidWord_top _ (by omega)) (system d hd a) c

theorem design_injective (d : ℕ) (hd : 3≤d) : Function.Injective (design d hd) := by
  intro a b eq
  apply full_recovery d (pathArray d hd)
  exact (fourLabels d).finsetCongr.finsetCongr.injective eq

theorem good_group {d : ℕ} (hd : 3≤d) {a : AllFillings d} (good : a∉symmetricFillings d hd) :
    Nat.card (automorphisms (design d hd a))=1 := by
  let E := automorphisms (system d hd a).blocks
  have one (g : E) : g=1 := by
    apply Subtype.ext
    by_contra ne
    exact good (mem_filter.mpr ⟨mem_univ _,g.val,ne,g.prop⟩)
  have small : Subsingleton E := ⟨fun g h => (one g).trans (one h).symm⟩
  have equiv := automorphismRelabel (fourLabels d) (system d hd a).blocks
  calc
    _ = Nat.card E := (Nat.card_congr equiv.toEquiv).symm
    _ = 1 := Nat.card_unique

/-- Distinct labelled designs on the exact host carrier with an explicit lower
bound on the number of designs of trivial full point group at the specified rank. -/
theorem many_asymmetric (d : ℕ) (hd : 3≤d) :
    ∃ G : Finset (Finset (Finset (Fin (4*2^d)))),
      (∀ D∈G, D.IsBlockDesign 3 4 ∧ (binaryIncidence D).rank+(d+1)=4*2^d ∧ Nat.card (automorphisms D)=1) ∧
      (3^(blockLoss d)-(4^(2^d)-1))*55296^(blockNumber (2^d)) ≤ 3^(blockLoss d)*G.card := by
  classical
  let : Fintype (AllFillings d) := Fintype.ofFinite _
  let E := symmetricFillings d hd
  let G := Eᶜ.image (design d hd)
  refine ⟨G,?_,?_⟩
  · intro D hD
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hD
    have rank := design_rank d hd a
    exact ⟨rank.1,rank.2,good_group hd (mem_compl.mp ha)⟩
  · have good : G.card=Eᶜ.card := card_image_of_injective _ (design_injective d hd)
    have total := card_add_card_compl E
    rw [← Nat.card_eq_fintype_card,full_card,← good] at total
    let W := 3^(blockLoss d)
    let U := 4^(2^d)-1
    let T := 55296^(blockNumber (2^d))
    have fixed : W*E.card≤U*T := symmetric_count d hd
    change (W-U)*T≤W*G.card
    have equal : W*E.card+W*G.card=W*T := by rw [← Nat.mul_add,total]
    rw [Nat.sub_mul]
    omega

/-- On 32 labelled points, more than 95 percent of the full 55,296^14 filling
space has trivial point automorphism group. -/
theorem thirtytwo_fraction : 20*(symmetricFillings 3 (by decide)).card < 55296^14 := by
  have b := symmetric_count 3 (by decide)
  change 1594323*(symmetricFillings 3 (by decide)).card≤65535*55296^14 at b
  omega

#print axioms design
#print axioms design_rank
#print axioms design_injective
#print axioms good_group
#print axioms many_asymmetric
#print axioms thirtytwo_fraction
end
end Erdos722.PathTransport
