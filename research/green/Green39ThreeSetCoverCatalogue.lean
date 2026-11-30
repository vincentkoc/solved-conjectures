import Green39ThreeSetCoverCompression
import Green39CompressedCoverProbability

/-! # Catalogue cost for unrestricted three-set covers -/

open Finset Green39ThreeSetCoverCompression Green39UniformTestFibres Green39TripleCatalogue
open Green39CatalogueTails Green39SliceExtensions Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39ThreeSetCoverCatalogue

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def smallThree (k m : ℕ) (A : Finset G) : Prop :=
  ∃ T X Y : Finset G,A+T=univ ∧ k ≤ X.card ∧ k ≤ Y.card ∧ (T+X+Y).card ≤ m

theorem clean_tail {k n K s H M r v : ℕ} {E : ℝ} (en : 0 ≤ E)
    (uniform : ∀ B : Finset G,B.card ≤ n → chance (fun A => A+B=univ) k ≤ E)
    (kp : 0 < k) (square : k*k ≤ Fintype.card G) (budget : n ≤ K*k)
    (sk : s ≤ k) (ht : H ≤ s) (rich : r*(H*H) < s*s)
    (leftCost : (((Fintype.card G)^3:ℕ):ℝ)*M.choose H*((s:ℝ)/k)^H<1)
    (rightCost : (((Fintype.card G)^2:ℕ):ℝ)*(s*M).choose H*((s:ℝ)/k)^H<1)
    (lastCost : ∀ m : ℕ,k ≤ m → m ≤ n → Fintype.card G*(m-r)^v < m^v) :
    chance (fun A : Finset G => ¬crowded K n M A ∧ smallThree k n A) k ≤
      (((s+1)*(s+1)*(v+1)*(Fintype.card G)^(s+s+v):ℕ):ℝ)*E := by
  classical
  let N := Fintype.card G
  let J := (small (G:=G) s ×ˢ small (G:=G) s) ×ˢ small (G:=G) v
  let cat := (J.image fun e => e.2+e.1.1+e.1.2).filter fun B => B.card ≤ n
  have count : cat.card ≤ (s+1)*(s+1)*(v+1)*N^(s+s+v) := by
    calc
      _ ≤ J.card := (card_filter_le ..).trans card_image_le
      _ = (small (G:=G) s).card*(small (G:=G) s).card*(small (G:=G) v).card := by simp [J]
      _ ≤ ((s+1)*N^s)*((s+1)*N^s)*((v+1)*N^v) :=
        Nat.mul_le_mul (Nat.mul_le_mul (small_count _ Fintype.card_pos) (small_count _ Fintype.card_pos)) (small_count _ Fintype.card_pos)
      _ = _ := by rw [pow_add,pow_add];ring
  have sub : good (fun A : Finset G => ¬crowded K n M A ∧ smallThree k n A) k ⊆
      good (fun A => ∃ B∈cat,A+B=univ) k := by
    intro A ha
    obtain ⟨ac,sp,T,X,Y,cov,kx,ky,sz⟩ := mem_good.mp ha
    have kt : k ≤ T.card := by
      have bound := card_add_le (s:=A) (t:=T)
      rw [cov,ac,card_univ] at bound
      exact Nat.le_of_mul_le_mul_left (square.trans bound) kp
    have nx := card_pos.mp (kp.trans_le kx)
    have ny := card_pos.mp (kp.trans_le ky)
    have xsmall := (card_le_card_add_right (s:=T+X) ny).trans sz
    have ysmall : (T+Y).card ≤ n := (card_le_card_add_right (s:=T+Y) nx).trans (by simpa only [add_right_comm T Y X] using sz)
    have tn := (card_le_card_add_right (s:=T) nx).trans xsmall
    have left' : (((Fintype.card G)*T.card*Y.card:ℕ):ℝ) ≤ ((Fintype.card G)^3:ℕ) := by
      exact_mod_cast (show N*T.card*Y.card ≤ N^3 by rw [pow_succ,pow_two];gcongr <;> exact Finset.card_le_univ _)
    have right' : ((Fintype.card G*T.card:ℕ):ℝ) ≤ ((Fintype.card G)^2:ℕ) := by
      exact_mod_cast (show N*T.card ≤ N^2 by rw [pow_two];gcongr;exact Finset.card_le_univ _)
    have xx : (s:ℝ)/X.card ≤ (s:ℝ)/k := div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast kp) (by exact_mod_cast kx)
    have yy : (s:ℝ)/Y.card ≤ (s:ℝ)/k := div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast kp) (by exact_mod_cast ky)
    obtain ⟨U,V,W,ux,vy,wt,us,vs,ws,full⟩ := compress A T X Y cov (card_pos.mp (kp.trans_le kt)) nx ny sp tn
      (xsmall.trans (budget.trans (Nat.mul_le_mul_left _ kt))) (ysmall.trans (budget.trans (Nat.mul_le_mul_left _ kt)))
      (sk.trans kx) (sk.trans ky) ht (lt_of_le_of_lt (by gcongr) leftCost) (lt_of_le_of_lt (by gcongr) rightCost)
      rich (lastCost _ kt tn)
    refine mem_good.mpr ⟨ac,W+U+V,mem_filter.mpr ⟨mem_image.mpr ⟨((U,V),W),?_,rfl⟩,?_⟩,full⟩
    · exact mem_product.mpr ⟨mem_product.mpr ⟨(Green39TripleCatalogue.small_iff ..).mpr us.le,
        (Green39TripleCatalogue.small_iff ..).mpr vs.le⟩,(Green39TripleCatalogue.small_iff ..).mpr ws⟩
    · exact (card_le_card (add_subset_add (add_subset_add wt ux) vy)).trans sz
  calc
    _ ≤ chance (fun A => ∃ B∈cat,A+B=univ) k := by
      unfold chance
      exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)
    _ ≤ ∑ B∈cat,chance (fun A => A+B=univ) k := chance_catalogue ..
    _ ≤ ∑ _B∈cat,E := sum_le_sum fun B hb => uniform B (mem_filter.mp hb).2
    _ = (cat.card:ℝ)*E := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast count) en

#print axioms clean_tail

end Green39ThreeSetCoverCatalogue
