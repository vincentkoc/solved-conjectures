import Green39ManySetCoverCompression
import Green39TestListGrowth
import Green39CompressedCoverProbability

/-! # Counting compressed covers for an arbitrary list of tests -/

open Finset Green39ArbitraryTestGrid Green39UniformTestFibres Green39TripleCatalogue
open Green39CatalogueTails Green39SliceExtensions Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39ManySetCoverCatalogue

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def smallMany (k h n : ℕ) (A : Finset G) : Prop :=
  ∃ T : Finset G, ∃ Ss : List (Finset G), A+T=univ ∧ Ss.length=h ∧
    (∀ S∈Ss,k ≤ S.card) ∧ (T+Ss.sum).card ≤ n

omit [AddCommGroup G] [DecidableEq G] in
private theorem entry {s : ℕ} {Us Ss : List (Finset G)} (sel : chosen s Us Ss) :
    Us∈Green39FiniteTestLists.box (List.replicate Ss.length (small (G:=G) s)) := by
  induction sel with
  | nil => simp [Green39FiniteTestLists.box]
  | cons h _ ih =>
    simp only [List.length_cons,List.replicate_succ,Green39FiniteTestLists.cons_mem]
    exact ⟨(Green39TripleCatalogue.small_iff ..).mpr h.2.le,ih⟩

theorem clean_tail {k h n K s H M r v : ℕ} {E : ℝ} (en : 0 ≤ E)
    (uniform : ∀ B : Finset G,B.card ≤ n → chance (fun A => A+B=univ) k ≤ E)
    (kp : 0<k) (square : k*k ≤ Fintype.card G) (budget : n ≤ K*k)
    (sp : 0<s) (sk : s ≤ k) (ht : H ≤ s) (rich : r*H^h < s^h)
    (thinCost : (((Fintype.card G)^(h+2):ℕ):ℝ)*(s^(h-1)*M).choose H*((s:ℝ)/k)^H<1)
    (lastCost : ∀ m : ℕ,k ≤ m → m ≤ n → Fintype.card G*(m-r)^v < m^v) :
    chance (fun A : Finset G => ¬crowded K n M A ∧ smallMany k h n A) k ≤
      (((s+1)^h*(v+1)*(Fintype.card G)^(h*s+v):ℕ):ℝ)*E := by
  classical
  let N := Fintype.card G
  let lists := Green39FiniteTestLists.box (List.replicate h (small (G:=G) s))
  let J := lists ×ˢ small (G:=G) v
  let cat := (J.image fun e => e.2+e.1.sum).filter fun B => B.card ≤ n
  have listSize : lists.card=(small (G:=G) s).card^h := by
    simp [lists,Green39FiniteTestLists.box_size]
  have count : cat.card ≤ (s+1)^h*(v+1)*N^(h*s+v) := by
    calc
      _ ≤ J.card := (card_filter_le ..).trans card_image_le
      _ = (small (G:=G) s).card^h*(small (G:=G) v).card := by simp [J,listSize]
      _ ≤ ((s+1)*N^s)^h*((v+1)*N^v) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (small_count _ Fintype.card_pos) _) (small_count _ Fintype.card_pos)
      _ = _ := by rw [mul_pow,pow_add,Nat.mul_comm h s,pow_mul];ring
  have sub : good (fun A : Finset G => ¬crowded K n M A ∧ smallMany k h n A) k ⊆
      good (fun A => ∃ B∈cat,A+B=univ) k := by
    intro A ha
    obtain ⟨ac,sparse,T,Ss,cov,rfl,sizes,sz⟩ := mem_good.mp ha
    have kt : k ≤ T.card := by
      have bound := card_add_le (s:=A) (t:=T)
      rw [cov,ac,card_univ] at bound
      exact Nat.le_of_mul_le_mul_left (square.trans bound) kp
    have pos : ∀ S∈Ss,S.Nonempty := fun S hs => card_pos.mp (kp.trans_le (sizes S hs))
    have tn := (card_le_card_add_right (s:=T) (Green39TestListGrowth.sum_nonempty Ss pos)).trans sz
    have growth (S : Finset G) (hs : S∈Ss) : (T+S).card ≤ K*T.card :=
      (Green39TestListGrowth.member_bound T Ss pos S hs).trans (sz.trans (budget.trans (Nat.mul_le_mul_left _ kt)))
    have indexCost : N*T.card*N^Ss.length ≤ N^(Ss.length+2) := by
      calc
        _ ≤ N*N*N^Ss.length := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (card_le_univ T))
        _ = _ := by rw [pow_add,pow_two];ring
    obtain ⟨Us,sel,W,wt,wv,full⟩ := Green39ManySetCoverCompression.compress A T Ss cov
      (card_pos.mp (kp.trans_le kt)) sparse tn growth sp kp sk ht sizes indexCost thinCost rich (lastCost _ kt tn)
    refine mem_good.mpr ⟨ac,W+Us.sum,mem_filter.mpr ⟨mem_image.mpr ⟨(Us,W),?_,rfl⟩,?_⟩,full⟩
    · exact mem_product.mpr ⟨entry sel,(Green39TripleCatalogue.small_iff ..).mpr wv⟩
    · exact (card_le_card (add_subset_add wt (Green39ManyListSelections.sum_subset sel))).trans sz
  calc
    _ ≤ chance (fun A => ∃ B∈cat,A+B=univ) k := by
      unfold chance
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)
    _ ≤ ∑ B∈cat,chance (fun A => A+B=univ) k := chance_catalogue ..
    _ ≤ ∑ _B∈cat,E := sum_le_sum fun B hb => uniform B (mem_filter.mp hb).2
    _ = (cat.card:ℝ)*E := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) en

#print axioms clean_tail

end Green39ManySetCoverCatalogue
