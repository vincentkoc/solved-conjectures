import Erdos478MixedCellMultiplicity
import Erdos478SimultaneousWeightedWindows

/-! # Weighted pair intersections, including unequal spans and deleted initial entries -/
namespace Erdos478.WeightedOverlaps
open Finset Real AnchorQuotients RisingOverlaps RisingOverlaps.RationalWindow
open scoped Classical
noncomputable section
variable {p ℓ v : ℕ} [Fact p.Prime]

/-- The additive constants are three in general, two after trimming either initial
position or with a common prime denominator divisor, and one on two coprime tails. -/
theorem regular_pair {α β γ : ℝ} (good : Regular α β γ p) (a b : Anchor ℓ v p)
    {c e : ZMod p} (hc : c≠0) (apart : a≠b ∨ c≠e) {L h M k : ℕ}
    (qa : a.q≤powerWindow α p) (qb : b.q≤powerWindow α p)
    (ha : h≤powerWindow β p) (hb : k≤powerWindow β p) (va : a.s+h<p) (vb : b.s+k<p) :
    let m : ℝ := (window a c L h ∩ window b e M k).card
    let err := ((max h k:ℕ):ℝ)/(p:ℝ)^γ
    m≤3+err ∧ (Shared a b ∨ 0<L ∨ 0<M → m≤2+err) ∧ (¬Shared a b → 0<L → 0<M → m≤1+err) := by
  let m := (window a c L h ∩ window b e M k).card
  obtain ⟨T⟩ := extract_matches a b c e L h M k (le_refl m)
  let u (i : Fin m) : Position ℓ v p := (a,T.left i)
  let w (i : Fin m) : Position ℓ v p := (b,T.right i)
  let D : Finset (Fin m) := univ
  let K := max h k
  let W := weightedScore 1 0 p (powerWindow α p) (powerWindow β p)
  let key := rationalKey u w
  have inj : Set.InjOn u D := fun _ _ _ _ eq => T.increasing.injective (congrArg Prod.snd eq)
  have matched (i : Fin m) (_ : i∈D) : valAt (u i).1 c (u i).2=valAt (w i).1 e (w i).2 := T.match_val i
  have diff (i : Fin m) (_ : i∈D) : u i≠w i := fun h =>
    T.exclude_alignment apart va i ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  have charge := determinant_charge D u w (fun _ => c) (fun _ => e) (max_le ha hb) inj
    (fun x _ => ⟨qa,le_max_of_le_left (T.left_bounds x).2,by change a.s+T.left x<p;have := (T.left_bounds x).2;omega,hc⟩)
    (fun x _ => ⟨qb,le_max_of_le_right (T.right_bounds x).2,by change b.s+T.right x<p;have := (T.right_bounds x).2;omega⟩)
    matched
  have ce : chargedPairs D (anchorPair u w) key=differentKeys D key := by
    ext z
    rw [mem_charged,mem_parallelPairs,mem_offDiag]
    simp only [differentKeys,mem_filter,mem_product]
    constructor
    · rintro ⟨⟨⟨x,y,_⟩,_⟩,ne⟩
      exact ⟨⟨x,y⟩,ne⟩
    · rintro ⟨⟨x,y⟩,ne⟩
      exact ⟨⟨⟨x,y,fun eq => ne (congrArg key eq)⟩,rfl⟩,ne⟩
  have cell : (D.filter fun i => anchorPair u w i=(a,b))=D := by
    apply filter_true_of_mem
    exact fun _ _ => rfl
  let fibre (x : Fin m) := (D.filter fun y => key y=key x).card
  have caps (x : Fin m) : fibre x≤3 ∧ (Shared a b ∨ 0<L ∨ 0<M → fibre x≤2) ∧
      (¬Shared a b → 0<L → 0<M → fibre x≤1) := by
    have cap := cell_key_cap D u w (fun _ => c) (fun _ => e) inj
      (fun i _ => T.left_bounds i) (fun i _ => T.right_bounds i) matched diff a b (key x)
    dsimp only at cap
    rw [cell] at cap
    exact cap
  have root : sqrt ((K:ℝ)^2*W)=(K:ℝ)*sqrt W := by rw [Real.sqrt_mul (sq_nonneg _),sqrt_sq (Nat.cast_nonneg _)]
  have bound (B : ℕ) (cap : ∀ x,fibre x≤B) : (m:ℝ)≤(B:ℝ)+(K:ℝ)/(p:ℝ)^γ := by
    have sq := key_excess_square D key (K:=B) (by
      intro x _
      convert cap x using 1
      congr 1
      ext t
      simp)
    have dc : D.card=m := by simp [D]
    rw [dc,←ce] at sq
    have sqr : ((m-B:ℕ):ℝ)^2≤((chargedPairs D (anchorPair u w) key).card:ℝ) := by exact_mod_cast sq
    have cut := Real.le_sqrt_of_sq_le (sqr.trans charge)
    rw [root] at cut
    have er := cut.trans (mul_le_mul_of_nonneg_left (regular_root ‹Fact p.Prime›.out.pos good) (Nat.cast_nonneg K))
    have add : (m:ℝ)≤(B:ℝ)+((m-B:ℕ):ℝ) := by exact_mod_cast (show m≤B+(m-B) by omega)
    rw [div_eq_mul_inv]
    exact add.trans (add_le_add_right er _)
  exact ⟨bound 3 (fun x => (caps x).1),fun trim => bound 2 (fun x => (caps x).2.1 trim),
    fun s l r => by simpa only [Nat.cast_one] using bound 1 (fun x => (caps x).2.2 s l r)⟩

#print axioms regular_pair
end
end Erdos478.WeightedOverlaps
