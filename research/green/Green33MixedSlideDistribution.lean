import Green33CrossSlideMean

/-! Exact hit probabilities for a matching of quotient layers. -/

open Finset Green33LayerSlides
open scoped Pointwise BigOperators
namespace Green33SlideProfile
variable {C G : Type*} [Fintype C] [DecidableEq C] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- A target misses every distinct-label cell precisely when all corrected
coordinates are outside their respective supports. -/
theorem match_miss (L : Finset C) (mate : C → C) (sep : ∀ i ∈ L, mate i ∉ L)
    (x : G) (S : C → Finset G) (unused : ∀ i, i ∉ L → S i = ∅) :
    (univ.filter fun h : C → G => ∀ i ∈ L, x - (h i + h (mate i)) ∉ S i).card =
      ∏ i, (S i)ᶜ.card := by
  classical
  let E := Green33SlideFloor.phaseChange L mate sep x
  rw [← Fintype.card_piFinset]
  have test (h : C → G) : (∀ i ∈ L, x - (h i + h (mate i)) ∉ S i) ↔
      E h ∈ Fintype.piFinset (fun i => (S i)ᶜ) := by
    rw [Fintype.mem_piFinset]
    constructor
    · intro hh i
      by_cases hi : i ∈ L
      · change (if i ∈ L then x - (h i + h (mate i)) else h i) ∈ (S i)ᶜ
        rw [if_pos hi]
        exact mem_compl.mpr (hh i hi)
      · simp [unused i hi]
    · intro hh i hi
      have t := mem_compl.mp (hh i)
      change (if i ∈ L then x - (h i + h (mate i)) else h i) ∉ S i at t
      simpa only [if_pos hi] using t
  apply card_bij (fun h _ => E h)
  · intro h hh
    exact (test h).mp (mem_filter.mp hh).2
  · intro _ _ _ _ he
    exact E.injective he
  · intro h hh
    exact ⟨E.symm h, mem_filter.mpr ⟨mem_univ _, (test _).mpr (by simpa using hh)⟩, E.apply_symm_apply h⟩

#print axioms match_miss
/-- The probability generating function of the number of hit cells. -/
theorem matching_pgf (L : Finset C) (mate : C → C) (sep : ∀ i ∈ L, mate i ∉ L)
    (x : G) (S : C → Finset G) (unused : ∀ i, i ∉ L → S i = ∅) (z : ℝ) :
    (𝔼 h : C → G, z ^ (L.filter fun i => x - (h i + h (mate i)) ∈ S i).card) =
      ∏ i, (1 + (S i).card / (Fintype.card G : ℝ) * (z-1)) := by
  classical
  let E := Green33SlideFloor.phaseChange L mate sep x
  let f (i : C) (t : G) : ℝ := if t ∈ S i then z else 1
  have point (h : C → G) :
      z ^ (L.filter fun i => x-(h i+h (mate i)) ∈ S i).card = ∏ i, f i (E h i) := by
    let A := L.filter fun i => x-(h i+h (mate i)) ∈ S i
    have term (i : C) : f i (E h i) = if i ∈ A then z else 1 := by
      by_cases hi : i ∈ L
      · change (if (if i ∈ L then x-(h i+h (mate i)) else h i) ∈ S i then z else 1) = _
        simp [A,hi]
      · simp [f,A,hi,unused i hi]
    simp_rw [term]
    change z ^ A.card = _
    simp only [prod_ite_mem,univ_inter,prod_const]
  have sum : (∑ h : C → G, ∏ i, f i (h i)) = ∏ i, ∑ j, f i j := by
    simpa using sum_prod_piFinset (univ : Finset G) f
  let K : ℝ := Fintype.card G
  have kp : K ≠ 0 := by dsimp [K]; positivity
  have row (i : C) : (∑ j, f i j)/K = 1 + (S i).card/K*(z-1) := by
    have eq (j : G) : f i j = (if j ∈ S i then z-1 else 0)+1 := by by_cases h : j ∈ S i <;> simp [f,h]
    simp_rw [eq]
    rw [sum_add_distrib]
    simp only [sum_ite_mem,univ_inter,sum_const,card_univ,nsmul_eq_mul,mul_one]
    change ((S i).card*(z-1)+K)/K = _
    field_simp
    ring
  rw [Fintype.expect_equiv E _ (fun h => ∏ i, f i (h i)) point,expect_eq_sum_div_card,sum]
  change _ = ∏ i, (1 + (S i).card / K * (z-1))
  simp_rw [← row]
  simp [prod_div_distrib,K]
#print axioms matching_pgf

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H] {m : ℕ+}
open Green33SlideFloor

omit [Fintype H] [DecidableEq H] in
private theorem translated_label (π : H →+ ZMod m) (a : H) (h : ZMod m → π.ker) :
    π (a + (h (π a) : H)) = π a := by
  rw [map_add, AddMonoidHom.mem_ker.mp (h _).property, add_zero]

theorem ordered_hit (π : H →+ ZMod m) (T : Finset H) (h : ZMod m → π.ker)
    (y : H) : y ∈ crossSet π (displaced π T h) ↔
      ∃ i ∈ lowerLabels (π y), 0 - (h i + h (π y-i)) ∈ block π T y i := by
  constructor
  · intro hy
    obtain ⟨⟨aa,bb⟩,ph,eq⟩ := mem_image.mp hy
    obtain ⟨ab,ne⟩ := mem_filter.mp ph
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_product.mp ab).1
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_product.mp ab).2
    change π (a + (h (π a) : H)) ≠ π (b + (h (π b) : H)) at ne
    simp only [translated_label] at ne
    have go (u v : H) (hu : u ∈ T) (hv : v ∈ T) (lt : (π u).val < (π v).val)
        (sum : (u + (h (π u) : H)) + (v + (h (π v) : H)) = y) :
        ∃ i ∈ lowerLabels (π y), 0 - (h i + h (π y-i)) ∈ block π T y i := by
      have r : π y - π u = π v := by rw [← sum, map_add, translated_label, translated_label]; abel
      have lo : π u ∈ lowerLabels (π y) := mem_filter.mpr ⟨mem_univ _, r.symm ▸ lt⟩
      refine ⟨π u,lo,?_⟩
      rw [block, if_pos lo, r]
      apply mem_filter.mpr
      refine ⟨mem_univ _,mem_add.mpr ⟨u,mem_filter.mpr ⟨hu,rfl⟩,v,mem_filter.mpr ⟨hv,rfl⟩,?_⟩⟩
      rw [← sum, zero_sub, AddSubgroup.coe_neg, AddSubgroup.coe_add]
      abel
    rcases lt_or_gt_of_ne (show (π a).val ≠ (π b).val from fun e => ne (ZMod.val_injective _ e)) with lt | gt
    · exact go a b ha hb lt eq
    · exact go b a hb ha gt ((add_comm _ _).trans eq)
  · rintro ⟨i,lo,hb⟩
    rw [block, if_pos lo] at hb
    obtain ⟨u,hu,v,hv,eq⟩ := mem_add.mp (mem_filter.mp hb).2
    obtain ⟨hu,ui⟩ := mem_filter.mp hu
    obtain ⟨hv,vi⟩ := mem_filter.mp hv
    let a := u + (h (π u) : H)
    let b := v + (h (π v) : H)
    apply mem_image.mpr
    refine ⟨(a,b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hv⟩,?_⟩,?_⟩
    · change π (u + (h (π u) : H)) ≠ π (v + (h (π v) : H))
      rw [translated_label,translated_label,ui,vi]
      exact fun e => (mem_filter.mp lo).2.ne (congrArg ZMod.val e)
    · change (u + (h (π u) : H)) + (v + (h (π v) : H)) = y
      rw [ui,vi]
      rw [zero_sub,AddSubgroup.coe_neg,AddSubgroup.coe_add] at eq
      linear_combination (norm := abel) eq

#print axioms ordered_hit

/-- Exact miss probability for sums with distinct quotient labels.
The same formula applies when the kernel or quotient has even order. -/
theorem cross_miss_count (π : H →+ ZMod m) (T : Finset H) (y : H) :
    (univ.filter fun h : ZMod m → π.ker => y ∉ crossSet π (displaced π T h)).card =
      ∏ i, ((block π T y i)ᶜ).card := by
  classical
  let L := lowerLabels (π y)
  have sep (i : ZMod m) (hi : i ∈ L) : π y-i ∉ L := by
    intro hi'
    have rev := (mem_filter.mp hi').2
    rw [sub_sub_cancel] at rev
    exact (lt_asymm (mem_filter.mp hi).2 rev)
  convert match_miss L (fun i => π y-i) sep (0 : π.ker) (block π T y)
    (fun i hi => by rw [block,if_neg hi]) using 2
  ext h
  simp only [mem_filter,mem_univ,true_and,ordered_hit,not_exists]
  dsimp only [L]
  exact forall_congr' fun _ => not_and
#print axioms cross_miss_count

/-- Fraction of the kernel occupied by the unshifted mixed sum cell. -/
noncomputable def cellDensity (π : H →+ ZMod m) (T : Finset H) (c i : ZMod m) : ℝ :=
  if i ∈ lowerLabels c then ((layer π T i + layer π T (c-i)).card : ℝ) / Fintype.card π.ker else 0

theorem cross_miss (π : H →+ ZMod m) (T : Finset H) (y : H) :
    ((univ.filter fun h : ZMod m → π.ker => y ∉ crossSet π (displaced π T h)).card : ℝ) /
        (Fintype.card π.ker : ℝ)^m.val = ∏ i, (1 - cellDensity π T (π y) i) := by
  classical
  let K : ℝ := Fintype.card π.ker
  have kp : 0 < K := by dsimp [K]; positivity
  have term (i : ZMod m) : ((block π T y i)ᶜ.card : ℝ) / K = 1 - cellDensity π T (π y) i := by
    rw [card_compl, Nat.cast_sub (card_le_univ _)]
    by_cases hi : i ∈ lowerLabels (π y)
    · rw [cellDensity, if_pos hi, block, if_pos hi, rowSupport_card _ _ _ _ _ (by abel)]
      change (K - _) / K = 1 - _ / K
      field_simp
    · rw [cellDensity, if_neg hi, block, if_neg hi]
      simp only [card_empty,Nat.cast_zero,sub_zero]
      exact div_self kp.ne'
  rw [cross_miss_count, Nat.cast_prod]
  simp_rw [← term]
  rw [prod_div_distrib]
  simp only [prod_const,card_univ,ZMod.card,K]
#print axioms cross_miss

end Green33SlideProfile
