import Erdos478MixedCellMultiplicity
import Erdos478SimultaneousWeightedWindows

/-! # Weighted joint image bounds for all rational denominators -/
namespace Erdos478.WeightedOverlaps
open Finset Real AnchorQuotients RisingOverlaps
open scoped Classical
noncomputable section
variable {p ℓ v : ℕ}

theorem all_rescaled_bound [Fact p.Prime] (S : Finset (Anchor ℓ v p))
    (c : Anchor ℓ v p → ZMod p) {Q H h : ℕ} (le : h≤H)
    (valid : ∀ a∈S,a.q≤Q ∧ a.s+h<p ∧ c a≠0) :
    (S.card:ℝ)*(h+1)≤(S.biUnion fun a => a.scaled h (c a)).card+3*(S.card:ℝ)^2+
      S.card*h*sqrt (weightedScore 1 0 p Q H) := by
  let P := S ×ˢ range (h+1)
  obtain ⟨D,r,sub,eq,spec⟩ := lost_indices P (Anchor.entry c)
  let u : Anchor.Slot ℓ v p → Position ℓ v p := id
  have maps (z) (m : z∈D) : anchorPair u r z∈S ×ˢ S :=
    mem_product.mpr ⟨(mem_product.mp (sub m)).1,(mem_product.mp (spec z m).1).1⟩
  have bounds (z) (m : z∈P) : z.1.q≤Q ∧ z.2≤h ∧ z.1.s+z.2<p ∧ c z.1≠0 := by
    obtain ⟨s,i⟩ := mem_product.mp m
    obtain ⟨q,v,n⟩ := valid _ s
    have hi := Nat.le_of_lt_succ (mem_range.mp i)
    exact ⟨q,hi,by omega,n⟩
  have mval (x) (m : x∈D) : valAt (u x).1 (c (u x).1) (u x).2=valAt (r x).1 (c (r x).1) (r x).2 :=
    (spec x m).2.2.symm
  have cap (s : Anchor ℓ v p × Anchor ℓ v p) (_ : s∈S ×ˢ S) (x) (_ : x∈D) (_ : anchorPair u r x=s) :
      ((D.filter (fun y => anchorPair u r y=s)).filter (fun y => rationalKey u r y=rationalKey u r x)).card≤3 :=
    (cell_key_cap D u r c c Function.injective_id.injOn
      (fun z m => ⟨Nat.zero_le _,(bounds z (sub m)).2.1⟩)
      (fun z m => ⟨Nat.zero_le _,(bounds _ (spec z m).1).2.1⟩)
      mval (fun z m => (spec z m).2.1.symm) s.1 s.2 (rationalKey u r x)).1
  have loss := loss_from_charged D (S ×ˢ S) (anchorPair u r) (rationalKey u r) (K:=3) maps (by
    intro s ms x mx sx
    convert cap s ms x mx sx using 1
    congr 1
    ext z
    simp)
  have charge := determinant_charge D u r c c le Function.injective_id.injOn (fun z m => bounds z (sub m))
    (fun z m => by have B := bounds _ (spec z m).1;exact ⟨B.1,B.2.1,B.2.2.1⟩) mval
  let W := weightedScore 1 0 p Q H
  have nz : 0≤W := sum_nonneg (fun z _ => pairWeight_nonneg p z)
  let T := chargedPairs D (anchorPair u r) (rationalKey u r)
  have root : sqrt (((S ×ˢ S).card:ℝ)*T.card)≤S.card*h*sqrt W := by
    apply (sqrt_le_left (by positivity)).mpr
    rw [card_product,Nat.cast_mul]
    calc _≤((S.card:ℝ)*S.card)*((h:ℝ)^2*W) := mul_le_mul_of_nonneg_left charge (by positivity)
         _=_ := by rw [mul_pow,Real.sq_sqrt nz];ring
  have num : (D.card:ℝ)+(S.biUnion (fun a => a.scaled h (c a))).card=S.card*(h+1:ℝ) := by
    dsimp only [P] at eq
    rw [Anchor.image_entries S c h,card_product,card_range] at eq
    exact_mod_cast eq
  change (D.card:ℝ)≤(3:ℕ)*((S ×ˢ S).card:ℝ)+sqrt (((S ×ˢ S).card:ℝ)*T.card) at loss
  rw [card_product,Nat.cast_mul] at loss root
  dsimp only [W] at root
  rw [←num]
  push_cast at loss
  linarith only [loss,root,pow_two (S.card:ℝ)]

theorem regular_rescaled [hp : Fact p.Prime] {a b g : ℝ} (good : Regular a b g p)
    (S : Finset (Anchor ℓ v p)) (c : Anchor ℓ v p → ZMod p) {h : ℕ} (le : h≤powerWindow b p)
    (valid : ∀ A∈S,A.q≤powerWindow a p ∧ A.s+h<p ∧ c A≠0) :
    (S.card:ℝ)*(h+1)≤(S.biUnion fun A => A.scaled h (c A)).card+3*(S.card:ℝ)^2+S.card*h/(p:ℝ)^g := by
  apply (all_rescaled_bound S c le valid).trans
  rw [div_eq_mul_inv]
  gcongr
  exact regular_root hp.out.pos good

#print axioms all_rescaled_bound
#print axioms regular_rescaled
end
end Erdos478.WeightedOverlaps
