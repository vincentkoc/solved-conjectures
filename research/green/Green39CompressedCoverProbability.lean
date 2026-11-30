import Green39SumsetCompression
import Green39TypicalPairMaximum
import Green39TripleCatalogue
import Green39SmallSumsetCoverTail
import Green39NewmanSliceTail

/-! # Applying a uniform fixed-centre estimate to the two-list compression catalogue -/

open Finset Real Green39SumsetCompression Green39SparseSumFibres Green39TripleCatalogue
open Green39SmallSumsetCoverTail Green39CatalogueTails Green39SliceExtensions Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39CompressedCoverProbability

variable {G : Type*} [Fintype G] [AddCommGroup G]

theorem catalogue_bound {k L M r s v m : ℕ} (kp : 0<k) (square : k*k ≤ Fintype.card G)
    {E : ℝ} (en : 0≤E) (uniform : ∀ B : Finset G, B.card ≤ m → chance (fun A => A+B=univ) k ≤ E) (big : L*m^2 < M^2*k) (fit : r ≤ k)
    (first : Fintype.card G*(Fintype.card G).choose r*(M*r)^s < k^s)
    (second : ∀ n : ℕ, k≤n → n ≤ m → Fintype.card G*(n-r)^v < n^v) :
    chance (fun A : Finset G => sparse A L ∧ smallMixedCover k m A) k ≤
      (((s+1)*(v+1)*(Fintype.card G)^(s+v):ℕ):ℝ)*
      E := by
  classical
  let J := small (G:=G) s ×ˢ small (G:=G) v
  let cat := (J.image fun p => p.1+p.2).filter fun B => B.card ≤ m
  have count : cat.card ≤ (s+1)*(v+1)*(Fintype.card G)^(s+v) := by
    calc
      _ ≤ J.card := (card_filter_le ..).trans card_image_le
      _ = (small (G:=G) s).card*(small (G:=G) v).card := card_product ..
      _ ≤ ((s+1)*(Fintype.card G)^s)*((v+1)*(Fintype.card G)^v) :=
        Nat.mul_le_mul (small_count s Fintype.card_pos) (small_count v Fintype.card_pos)
      _ = _ := by rw [pow_add];ring
  have sub : good (fun A : Finset G => sparse A L ∧ smallMixedCover k m A) k ⊆
      good (fun A => ∃ B ∈ cat, A+B=univ) k := by
    intro A ha
    obtain ⟨ac,sp,T,S,cov,ks,sz⟩ := mem_good.mp ha
    have bound := card_add_le (s:=A) (t:=T)
    rw [cov,card_univ,ac] at bound
    have kt : k≤T.card := by
      by_contra! bad
      exact (not_lt_of_ge (square.trans bound)) (Nat.mul_lt_mul_of_pos_left bad kp)
    have up := (card_le_card_add_right (s:=T) (card_pos.mp (kp.trans_le ks))).trans sz
    have mass := (Nat.mul_le_mul_left L (Nat.pow_le_pow_left sz 2)).trans_lt (big.trans_le (Nat.mul_le_mul_left _ kt))
    have pre := Nat.mul_le_mul_right ((M*r)^s) (Nat.mul_le_mul_left (Fintype.card G) (Nat.choose_le_choose r T.card_le_univ))
    obtain ⟨U,_,V,_,uc,vc,cover,smallUV⟩ := compress A S T cov sp mass (fit.trans kt)
      ((pre.trans_lt first).trans_le (Nat.pow_le_pow_left ks s)) (second _ kt up)
    refine mem_good.mpr ⟨ac,U+V,?_,cover⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(U,V),mem_product.mpr ⟨(Green39TripleCatalogue.small_iff ..).mpr uc,(Green39TripleCatalogue.small_iff ..).mpr vc⟩,rfl⟩,smallUV.trans sz⟩
  calc
    _ ≤ chance (fun A => ∃ B ∈ cat, A+B=univ) k := by
      unfold chance
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast card_le_card sub
    _ ≤ ∑ B ∈ cat, chance (fun A => A+B=univ) k := chance_catalogue cat _ _
    _ ≤ ∑ _B ∈ cat, E := sum_le_sum fun B hb => uniform B (mem_filter.mp hb).2
    _ = (cat.card:ℝ)*E := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) en

#print axioms catalogue_bound

end Green39CompressedCoverProbability
