import Erdos478TwoFifthsFareyImages

/-! # Floor and image bounds for complete Farey windows at arbitrary real cutoffs -/
namespace Erdos478.LogFarey
open Finset Real AnchorQuotients RisingOverlaps WeightedOverlaps
open scoped Classical
noncomputable section

theorem cut_image {p q h : ℕ} [Fact p.Prime] (qp : q<p) (valid : q*h<p) (sep : q^2*(h+1)≤p)
    {r δ : ℝ} (density : (q:ℝ)^2≤(h+1:ℝ)*r) (root : sqrt (weightedScore 1 0 p q h)≤δ) :
    let I := fareyIntervals p q h
    I⊆Ico 1 p ∧ I.card=(∑ j∈Icc 2 q,j.totient)*(h+1) ∧
      (I.card:ℝ)-((I.image (fun i => i.factorial%p)).card:ℝ)≤I.card*(3*r+δ) := by
  let S := allAnchors qp
  have hvalid := allAnchors_valid qp valid
  have size := full_index_card qp sep
  have C : S.card=(∑ j∈Icc 2 q,j.totient) := allAnchors_card qp
  let I := indices S h
  have count : (I.card:ℝ)=S.card*(h+1:ℝ) := by
    have e : I.card=S.card*(h+1) := C ▸ size
    exact_mod_cast e
  have eq : (I.image (fun i => i.factorial%p)).card=(S.biUnion (fun a => a.scaled h 1)).card := by
    rw [canonical_image_eq,card_image_of_injective _ (ZMod.val_injective p)]
  have loss := all_rescaled_bound S (fun _ => 1) (H:=h) (le_refl h)
    (fun a m => ⟨(hvalid a m).1,(hvalid a m).2,one_ne_zero⟩)
  have n : (S.card:ℝ)≤(h+1:ℝ)*r := (show (S.card:ℝ)≤(q:ℝ)^2 by exact_mod_cast anchor_count S (fun a m => (hvalid a m).1)).trans density
  have n2 := mul_le_mul_of_nonneg_left n (Nat.cast_nonneg S.card)
  have charge := mul_le_mul_of_nonneg_left root (show 0≤(S.card:ℝ)*h by positivity)
  have δn := (sqrt_nonneg _).trans root
  dsimp only
  rw [intervals_eq qp]
  refine ⟨indices_sub_host (fun a m => (hvalid a m).2),size,?_⟩
  change (I.card:ℝ)-((I.image (fun i => i.factorial%p)).card:ℝ)≤I.card*(3*r+δ)
  rw [eq,count]
  nlinarith only [loss,n2,charge,mul_nonneg (Nat.cast_nonneg S.card) δn]

theorem cut_area {p q h : ℕ} {x y : ℝ} (wide : 8≤x) (qfloor : q=⌊x⌋₊)
    (yn : 0≤y) (hfloor : h=⌊y⌋₊) (size : (fareyIntervals p q h).card=(∑ j∈Icc 2 q,j.totient)*(h+1)) :
    x^2*y≤2304*((fareyIntervals p q h).card:ℝ) := by
  let n := q/4
  have cnt := farey_quadratic q
  have num : (n:ℝ)^2≤36*((farey q).card:ℝ) := by exact_mod_cast cnt
  have fq : x<(q:ℝ)+1 := qfloor ▸ Nat.lt_floor_add_one x
  have rem : q≤4*n+3 := by dsimp only [n];omega
  have rem' : (q:ℝ)≤4*n+3 := by exact_mod_cast rem
  have q8 : x≤8*n := by linarith
  have power := pow_le_pow_left₀ (by linarith : 0≤x) q8 2
  have bound : x^2≤2304*(farey q).card := by linarith only [power,num]
  have yy : y≤(h:ℝ)+1 := hfloor ▸ (Nat.lt_floor_add_one y).le
  have area := mul_le_mul bound yy yn (by positivity)
  rw [size,←farey_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  linarith only [area]

#print axioms cut_image
#print axioms cut_area
end
end Erdos478.LogFarey
