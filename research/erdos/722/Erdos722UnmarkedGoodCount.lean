import Erdos722UnmarkedLatinSeparation

/-! # Simultaneous exclusion of all affine stars and of nontrivial point symmetries -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings AffineStar
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def starredFillings (d : ℕ) (M : Matching (Cube d)) := (univ : Finset (AllFillings d)).filter fun a =>
  ∃ o, HasAffineStar (cubeRule d) (fullRule d M a) o

theorem any_star_count (d : ℕ) (M : Matching (Cube d)) :
    64^(pencilSize d)*(starredFillings d M).card ≤ (2^d)*55296^(blockNumber (2^d)) := by
  let site (o : Cube d) := (univ : Finset (AllFillings d)).filter fun a =>
    HasAffineStar (cubeRule d) (fullRule d M a) o
  have cover : starredFillings d M ⊆ univ.biUnion site := by
    intro a h
    obtain ⟨o,ho⟩ := (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨o,mem_univ _,mem_filter.mpr ⟨mem_univ _,ho⟩⟩
  have each (o : Cube d) : 64^pencilSize d*(site o).card≤55296^blockNumber (2^d) := by
    have eq : (site o).card=Nat.card {a : AllFillings d // HasAffineStar (cubeRule d) (fullRule d M a) o} := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    rw [eq];exact unique_point_bound M o
  have b := Nat.mul_le_mul_left (64^pencilSize d) ((card_le_card cover).trans card_biUnion_le)
  rw [mul_sum] at b
  have n : Fintype.card (Cube d)=2^d := by simp [Cube]
  simpa [n] using b.trans (sum_le_sum (fun i _ => each i))

def unmarkedGood (d : ℕ) (hd : 3≤d) :=
  (univ : Finset (AllFillings d)) \ ((symmetricFillings d hd) ∪ starredFillings d (pathArray d hd))

theorem unmarked_properties {d : ℕ} {hd : 3≤d} {a : AllFillings d} (h : a∈unmarkedGood d hd) :
    Nat.card (automorphisms (design d hd a))=1 ∧ StarFree (system d hd a) := by
  have off := (mem_sdiff.mp h).2
  refine ⟨good_group hd (fun ha => off (mem_union_left _ ha)),?_⟩
  intro o ho
  exact off (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,o,ho⟩))

/-- A lower bound for the number of independent choices yielding systems with
neither any point automorphism other than the identity nor any affine star. -/
theorem unmarked_count (d : ℕ) (hd : 3≤d) :
    let n := 2^d
    let W := 3^(blockLoss d)
    let V := 64^(pencilSize d)
    (W*V-(4^n-1)*V-n*W)*55296^(blockNumber n) ≤ W*V*(unmarkedGood d hd).card := by
  let E := symmetricFillings d hd
  let F := starredFillings d (pathArray d hd)
  let U := E∪F
  let G := unmarkedGood d hd
  let n := 2^d
  let W := 3^blockLoss d
  let V := 64^pencilSize d
  let T := 55296^blockNumber n
  have e : W*E.card≤(4^n-1)*T := symmetric_count d hd
  have f : V*F.card≤n*T := any_star_count d _
  have u : U.card≤E.card+F.card := card_union_le ..
  have part : G.card+U.card=T := by
    change (univ\U).card+U.card=_
    rw [card_sdiff_of_subset (subset_univ _),Nat.sub_add_cancel (card_le_card (subset_univ _)),
      card_univ,← Nat.card_eq_fintype_card,full_card]
  have a := Nat.mul_le_mul_left V e
  have b := Nat.mul_le_mul_left W f
  have c := Nat.mul_le_mul_left (W*V) u
  have eq := congrArg ((W*V)*·) part
  change (W*V-(4^n-1)*V-n*W)*T≤W*V*G.card
  rw [Nat.sub_mul,Nat.sub_mul]
  rw [Nat.mul_add] at eq
  ring_nf at a b c eq ⊢
  omega

#print axioms starredFillings
#print axioms any_star_count
#print axioms unmarkedGood
#print axioms unmarked_properties
#print axioms unmarked_count
end
end Erdos722.PathTransport
