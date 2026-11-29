import Erdos478UniversalWindowOverlap
import Erdos478CanonicalRationalWindowImages

/-! # The joint image across unrestricted denominator classes -/
namespace Erdos478.RisingOverlaps
open Finset AnchorQuotients
open scoped Classical
noncomputable section
variable {p ℓ v Q H : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem shrink_good (good : ¬Hit 1 0 p Q H) {h : ℕ} (le : h≤H) : ¬Hit 1 0 p Q h := by
  rintro ⟨z,m,d⟩
  exact good ⟨z,pairs_mono (le_refl _) le m,d⟩

theorem window_size (good : ¬Hit 1 0 p Q H) (a : Anchor ℓ v p) (qa : a.q≤Q) {h : ℕ}
    (hH : h≤H) (va : a.s+h<p) {c : ZMod p} (nz : c≠0) (L : ℕ) :
    (window a c L h).card=h+1-L := by
  classical
  let r := a.q.minFac
  let A : Anchor r (a.q.factorization r) p := { a with valuation := rfl }
  have base : 1<a.q := by have := a.proper;have := a.fraction_pos;omega
  have prime : r.Prime := Nat.minFac_prime (by omega)
  have val := prime.factorization_pos_of_dvd (by omega : a.q≠0) (Nat.minFac_dvd a.q)
  have count := Anchor.scaled_card_at_good prime val (shrink_good good hH) A qa va nz
  change ((range (h+1)).image (valAt a c)).card=h+1 at count
  have inject := card_image_iff.mp (count.trans (card_range _).symm)
  rw [window,card_image_of_injOn (fun i hi j hj eq => inject (mem_range.mpr (by have := (mem_Icc.mp hi).2;omega))
    (mem_range.mpr (by have := (mem_Icc.mp hj).2;omega)) eq),Nat.card_Icc]

theorem uniform_union_lower {ι α : Type*} [DecidableEq ι] [DecidableEq α] (S : Finset ι)
    (F : ι → Finset α) (m K : ℕ) (size : ∀ x∈S,(F x).card=m)
    (overlap : ∀ x∈S,∀ y∈S,x≠y → (F x∩F y).card≤K) :
    S.card*m≤(S.biUnion F).card+K*S.card.choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S outside ih =>
    have rest := ih (fun y hy => size y (mem_insert_of_mem hy)) (fun y hy z hz =>
      overlap y (mem_insert_of_mem hy) z (mem_insert_of_mem hz))
    have eq : F x∩S.biUnion F=S.biUnion (fun y => F x∩F y) := by ext z;simp;grind
    have loss : (F x∩S.biUnion F).card≤S.card*K := by
      rw [eq]
      apply card_biUnion_le.trans
      exact (sum_le_sum (fun y hy => overlap x (mem_insert_self ..) y (mem_insert_of_mem hy)
        (fun e => outside (e ▸ hy)))).trans_eq (by simp)
    have inc := card_union_add_card_inter (F x) (S.biUnion F)
    have sx := size x (mem_insert_self ..)
    rw [biUnion_insert,card_insert_of_notMem outside,Nat.choose_succ_succ,Nat.choose_one_right,Nat.succ_mul,
      Nat.mul_add,mul_comm K S.card]
    change S.card*m+m≤(F x∪S.biUnion F).card+(S.card*K+K*S.card.choose 2)
    omega

theorem mixed_family (good : ¬Hit 1 0 p Q H) {h : ℕ} (hH : h≤H) (S : Finset (Anchor ℓ v p))
    (c : Anchor ℓ v p → ZMod p) (valid : ∀ a∈S,a.q≤Q ∧ a.s+h<p ∧ c a≠0) :
    let D := (S.biUnion (fun a => a.scaled h (c a))).card
    S.card*(h+1)≤D+3*S.card.choose 2 ∧ S.card*h≤D+2*S.card.choose 2 := by
  have size (a) (ha : a∈S) (L : ℕ) := window_size good a (valid a ha).1 hH (valid a ha).2.1 (valid a ha).2.2 L
  have ov (a) (ha : a∈S) (b) (hb : b∈S) (ab : a≠b) (L : ℕ) :=
    mixed_intersections (L:=L) (M:=L) good (valid a ha).1 (valid b hb).1 hH hH
      (va:=(valid a ha).2.1) (vb:=(valid b hb).2.1) (e:=c b) (valid a ha).2.2 (Or.inl ab)
  constructor
  · apply uniform_union_lower
    · intro a ha;simpa only [window_zero,Nat.sub_zero] using size a ha 0
    · intro a ha b hb ab;simpa only [window_zero] using (ov a ha b hb ab 0).1
  · have tails := uniform_union_lower S (fun a => window a (c a) 1 h) h 2
      (fun a ha => by simpa only [Nat.add_sub_cancel] using size a ha 1)
      (fun a ha b hb ab => (ov a ha b hb ab 1).2.1 (Or.inr (Or.inl (by decide))))
    apply tails.trans (Nat.add_le_add_right (card_le_card ?_) _)
    apply biUnion_mono
    intro a _
    rw [←window_zero]
    exact image_subset_image (Icc_subset_Icc (by decide) le_rfl)

theorem canonical_mixed_family (good : ¬Hit 1 0 p Q H) {h : ℕ} (hH : h≤H) (S : Finset (Anchor ℓ v p))
    (valid : ∀ a∈S,a.q≤Q ∧ a.s+h<p) :
    let D := ((indices S h).image (fun i => i.factorial%p)).card
    S.card*(h+1)≤D+3*S.card.choose 2 ∧ S.card*h≤D+2*S.card.choose 2 := by
  simp only [canonical_image_eq,card_image_of_injective _ (ZMod.val_injective p)]
  exact mixed_family good hH S (fun _ => 1) fun a ha => ⟨(valid a ha).1,(valid a ha).2,one_ne_zero⟩

#print axioms mixed_family
#print axioms canonical_mixed_family
end
end Erdos478.RisingOverlaps
