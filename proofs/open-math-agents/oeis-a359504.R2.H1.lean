import OMAReductions.R_oeis_a359504_R2

/-!
# Squarefree representatives of minus one for A359504

Proof by @vincentkoc for the reduction by @vick33 (OMA #167955). Joel Brennan
defined A359504. Sudharsan Rajendiran contributed the registered statement.

Andrew R. Booker and Carl Pomerance proved the stronger all-residues theorem
for every prime greater than seven in *Squarefree smooth numbers and Euclidean
prime generators*, Theorem 1. https://arxiv.org/abs/1607.01557

Write N = p−1 and L = floor(log₂ N)+1. Popular products of two distinct primes
generate a subgroup of small index. Kneser's theorem bounds the number of
popular products needed for a correction inside the subgroup. In the quotient,
adding a prime outside the final stabilizer increases the number of attainable
cosets. An elementary sieve bounds the index of that stabilizer. The pair
representations then avoid all prime factors that have already been used.

This gives all nonzero residues when N ≥ 2²¹. Below this bound the file
checks witnesses k*p−1 for the requested residue. The large-prime estimate
uses the least-common-multiple bound from Mathlib and a square-root error
estimate for counting integers coprime to a finite set of primes.

The Kneser formalization is by Mantas Bakšys and Yaël Dillies (Apache 2.0,
YaelDillies/MiscYD), via plby/lean-proofs and @BetAdmin237's OMA proof #2634.
https://github.com/lefttosolve2/open-math-agents/pull/2634

The finite checker adapts the bitmask primitives in Dmitry Golubev's OMA
proof #220861 and @irreg's A366274 certificate. Neal Patel's license notice
for the sieve is retained with those primitives.
https://github.com/lefttosolve2/open-math-agents/pull/220861
https://github.com/lefttosolve2/open-math-agents/blob/c0f0f1b365cebb115d11f240f6aca0b7cbae8a65/proofs/oeis-a366274.R1.H2.R1.H2.R1.H2.lean
-/

section
section
open Function MulAction
open scoped Pointwise
namespace Finset
variable {ι α : Type*}
section Group
variable [Group α] [DecidableEq α] {s t : Finset α} {a : α}
instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)
def mulStab (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}
@[simp]
lemma mem_mulStab (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s = s := by
  rw [mulStab, mem_filter, mem_div, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩
lemma mulStab_subset_div : s.mulStab ⊆ s / s := filter_subset _ _
lemma mulStab_subset_div_right (ha : a ∈ s) : s.mulStab ⊆ s / {a} := by
  refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset ha
@[simp]
lemma coe_mulStab (hs : s.Nonempty) : (s.mulStab : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_mulStab hs]
lemma mem_mulStab_iff_subset_smul_finset (hs : s.Nonempty) : a ∈ s.mulStab ↔ s ⊆ a • s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]
lemma mem_mulStab_iff_smul_finset_subset (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s ⊆ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]
lemma mem_mulStab' (hs : s.Nonempty) : a ∈ s.mulStab ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']
@[simp]
lemma mulStab_empty : mulStab (∅ : Finset α) = ∅ := by simp [mulStab]
@[simp]
lemma mulStab_singleton (a : α) : mulStab ({a} : Finset α) = 1 := by
  simp [mulStab, singleton_one, filter_true_of_mem]
lemma Nonempty.of_mulStab : s.mulStab.Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStab_empty
@[simp]
lemma one_mem_mulStab : (1 : α) ∈ s.mulStab ↔ s.Nonempty :=
  ⟨fun h ↦ Nonempty.of_mulStab ⟨_, h⟩, fun h ↦ (mem_mulStab h).2 <| one_smul _ _⟩
protected alias ⟨_, Nonempty.one_mem_mulStab⟩ := one_mem_mulStab
lemma Nonempty.mulStab (h : s.Nonempty) : s.mulStab.Nonempty := ⟨_, h.one_mem_mulStab⟩
@[simp]
lemma mulStab_nonempty : s.mulStab.Nonempty ↔ s.Nonempty := ⟨Nonempty.of_mulStab, Nonempty.mulStab⟩
@[simp]
lemma card_mulStab_eq_one : #s.mulStab = 1 ↔ s.mulStab = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, card_one]⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  rw [ha]
  rw [eq_singleton_iff_nonempty_unique_mem, mulStab_nonempty, ← one_mem_mulStab] at ha
  rw [← ha.2 _ ha.1, singleton_one]
lemma Nonempty.mulStab_nontrivial (h : s.Nonempty) : s.mulStab.Nontrivial ↔ s.mulStab ≠ 1 :=
  nontrivial_iff_ne_singleton h.one_mem_mulStab
lemma subset_mulStab_mul_left (ht : t.Nonempty) : s.mulStab ⊆ (s * t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_mulStab hs, mem_mulStab (hs.mul ht)]
  rintro a h
  rw [← smul_mul_assoc, h]
@[simp]
lemma mulStab_mul (s : Finset α) : s.mulStab * s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact mul_empty _
  · simp only [← coe_inj, hs, coe_mul, coe_mulStab, stabilizer_mul_self]
lemma mul_subset_right_iff (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ t.mulStab := by
  simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
    ← mem_mulStab_iff_smul_finset_subset ht, subset_iff]
lemma mul_subset_right : s ⊆ t.mulStab → s * t ⊆ t := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  · exact (mul_subset_right_iff ht).2
lemma smul_mulStab (ha : a ∈ s.mulStab) : a • s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_smul_finset, coe_mulStab hs, smul_coe_set ha]
@[simp]
lemma mulStab_mul_mulStab (s : Finset α) : s.mulStab * s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStab,
      ← sup_eq_biUnion, sup_const hs.mulStab]
lemma inter_mulStab_subset_mulStab_union : s.mulStab ∩ t.mulStab ⊆ (s ∪ t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_mulStab (hs.mono subset_union_left), smul_finset_union,
    (mem_mulStab hs).mp (mem_of_mem_inter_left hx),
    (mem_mulStab ht).mp (mem_of_mem_inter_right hx)]
end Group
variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}
lemma mulStab_subset_div_left (ha : a ∈ s) : s.mulStab ⊆ {a} / s := by
  refine fun b hb ↦ mem_div.2 ⟨_, mem_singleton_self _, _, ?_, div_div_cancel _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rwa [← hb, ← inv_smul_mem_iff, smul_eq_mul, inv_mul_eq_div] at ha
lemma subset_mulStab_mul_right (hs : s.Nonempty) : t.mulStab ⊆ (s * t).mulStab := by
  rw [mul_comm]; exact subset_mulStab_mul_left hs
@[simp]
lemma mul_mulStab (s : Finset α) : s * s.mulStab = s := by rw [mul_comm]; exact mulStab_mul _
@[simp]
lemma mul_mulStab_mul_mul_mul_mulStab_mul :
    s * (s * t).mulStab * (t * (s * t).mulStab) = s * t := by
  rw [mul_mul_mul_comm, mulStab_mul_mulStab, mul_mulStab]
lemma smul_finset_mulStab_subset (ha : a ∈ s) : a • s.mulStab ⊆ s :=
  (smul_finset_subset_smul ha).trans s.mul_mulStab.subset
lemma mul_subset_left_iff (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ s.mulStab := by
  rw [mul_comm, mul_subset_right_iff hs]
lemma mul_subset_left : t ⊆ s.mulStab → s * t ⊆ s := by rw [mul_comm]; exact mul_subset_right
@[simp]
lemma mulStab_idem (s : Finset α) : s.mulStab.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.mulStab, coe_mulStab hs]
  simp
@[simp]
lemma mulStab_smul (a : α) (s : Finset α) : (a • s).mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]
lemma mulStab_image_coe_quotient (hs : s.Nonempty) :
    (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).mulStab = 1 := by
  simp_rw [← coe_inj, coe_mulStab (hs.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]
lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStab (ht : t.Nonempty) (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)) = s * t.mulStab := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]
omit [DecidableEq α] in
lemma preimage_image_quotientMk_mulStabilizer (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ stabilizer α (s : Set α)) s)) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab hs s, ← coe_mul, mul_mulStab]
lemma pairwiseDisjoint_smul_finset_mulStab (s : Finset α) :
    (Set.range fun a : α ↦ a • s.mulStab).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStab hs]
  exact fun h ↦ isBlock_subgroup h
lemma disjoint_smul_finset_mulStab_mul_mulStab :
    ¬a • s.mulStab ⊆ t * s.mulStab → Disjoint (a • s.mulStab) (t * s.mulStab) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [s.pairwiseDisjoint_smul_finset_mulStab.eq (Set.mem_range_self _) (Set.mem_range_self _) h]
  exact subset_biUnion_of_mem (· • mulStab s) hb
lemma card_mulStab_dvd_card_mul_mulStab (s t : Finset α) : #t.mulStab ∣ #(s * t.mulStab) :=
  card_dvd_card_smul_right <|
    t.pairwiseDisjoint_smul_finset_mulStab.subset <| Set.image_subset_range _ _
lemma card_mulStab_dvd_card (s : Finset α) : #s.mulStab ∣ #s := by
  simpa only [mul_mulStab] using s.card_mulStab_dvd_card_mul_mulStab s
lemma card_mulStab_le_card : #s.mulStab ≤ #s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rfl
  · exact Nat.le_of_dvd hs.card_pos s.card_mulStab_dvd_card
private abbrev fintypeStabilizerOfMulStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_mulStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStab hs).2 a.2⟩, Subtype.ext rfl⟩
lemma card_mulStab_dvd_card_mulStab (hs : s.Nonempty) (h : s.mulStab ⊆ t.mulStab) :
    #s.mulStab ∣ #t.mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_mulStab hs, coe_mulStab ht, SetLike.coe_subset_coe] at h
  let _ : Fintype (stabilizer α s) := fintypeStabilizerOfMulStab hs
  let _ : Fintype (stabilizer α t) := fintypeStabilizerOfMulStab ht
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(t.mulStab.attach.map
      ⟨Subtype.map id fun _ ↦ (mem_mulStab ht).1, Subtype.map_injective _ injective_id⟩)
    simp
lemma card_mulStab_mul_card_image_coe' (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    #t.mulStab * #((Finset.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)) = #(s * t.mulStab) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ ((Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s))
  have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp
lemma card_mul_card_eq_mulStab_card_mul_coe (s t : Finset α) :
    #(s * t) = #(s * t).mulStab * #((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (s * t))) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) ↑(s * t))
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabilizer] at temp
  simpa [-coe_mul] using Fintype.card_congr temp
lemma card_mulStab_mul_card_image_coe (s t : Finset α) :
    #(s * t).mulStab *
      #(((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) =
        #(s * t) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  let this := QuotientGroup.preimageMkEquivSubgroupProdSet (stabilizer α (↑(s * t) : Set α))
    (((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))
  have image_coe_mul :
    ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (↑(s * t) : Set α))) =
      ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) := by
    simpa [coe_mul] using Set.image_mul (QuotientGroup.mk' (stabilizer α (↑(s * t) : Set α)))
  rw [← image_coe_mul, preimage_image_quotientMk_mulStabilizer, image_coe_mul] at this
  have that :
    (stabilizer α (↑(s * t) : Set α) ×
      ↥(((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))) =
      ((s * t).mulStab ×
        ↥(((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  let temp := this.trans (Equiv.cast that)
  replace temp := Fintype.card_congr temp
  simp only [Fintype.card_prod, Fintype.card_coe] at temp
  have h1 : Fintype.card ((s * t : Finset α) : Set α) = Fintype.card (s * t) := by congr
  have h2 : ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) =
    ↑(((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) := by simp
  have h3 :
    Fintype.card (((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) =
      Fintype.card (((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) *
        ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) := by
    simp_rw [h2]
    congr
  simp only [h1, h3, Fintype.card_coe] at temp
  rw [temp]
lemma subgroup_mul_card_eq_mul_of_mul_stab_subset (s : Subgroup α) [DecidablePred (· ∈ s)]
    (t : Finset α) (hst : (s : Set α) ⊆ t.mulStab) : Nat.card s * #((Finset.image ((↑) : α → α ⧸ s) t)) = #t := by
  suffices h : (t : Set α) * s = t by
    simpa [h, eq_comm] using s.card_mul_eq_card_subgroup_mul_card_quotient  t
  apply Set.Subset.antisymm (Set.Subset.trans (Set.mul_subset_mul_left hst) _)
  · intro x
    rw [Set.mem_mul]
    aesop
  · rw [← coe_mul, mul_mulStab]
lemma mulStab_quotient_commute_subgroup (s : Subgroup α) [DecidablePred (· ∈ s)] (t : Finset α)
    (hst : (s : Set α) ⊆ t.mulStab) : ((Finset.image ((↑) : α → α ⧸ s) t.mulStab)) = ((Finset.image ((↑) : α → α ⧸ s) t)).mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have hti : (image (QuotientGroup.mk (s := s)) t).Nonempty := by aesop
  ext x;
  simp only [mem_image, mem_mulStab hti]
  constructor
  · rintro ⟨a, hax⟩
    rw [← hax.2]
    ext z
    simp only [mem_smul_finset, mem_image, smul_eq_mul, exists_exists_and_eq_and]
    constructor
    · rintro ⟨b, hbt, hbaz⟩
      use (b * a)
      rw [← mul_mulStab t]
      refine ⟨mul_mem_mul hbt hax.1, ?_⟩
      rw [← hbaz, QuotientGroup.mk_mul, mul_comm]
    · rintro ⟨b, hbt, hbz⟩
      rw [← hbz, ← mul_mulStab t, mul_comm]
      use a⁻¹ * b
      refine ⟨mul_mem_mul ?_ hbt, by simp⟩
      rw [← mem_coe, coe_mulStab ht]
      aesop
  · intro hx
    have : s ≤ stabilizer α t := by aesop
    obtain ⟨y, hyx⟩ := Quotient.exists_rep x
    refine ⟨y, (mem_mulStab_iff_subset_smul_finset ht).mpr ?_, by simpa⟩
    intros z hzt
    replace hx : image QuotientGroup.mk (y • t) = image (QuotientGroup.mk (s := s)) t := by
      rw [← hx, ← hyx]
      exact image_smul_comm QuotientGroup.mk y t (congrFun rfl)
    have hyz : QuotientGroup.mk z ∈ image (QuotientGroup.mk (s := s)) (y • t) := by aesop
    simp only [mem_image] at hyz
    obtain ⟨a, ha, hayz⟩ := hyz
    obtain ⟨b, hbt, haby⟩ := mem_smul_finset.mp ha
    subst a
    rw [QuotientGroup.eq, smul_eq_mul] at hayz
    replace : ∃ c ∈ mulStab t, (y • b)⁻¹ * z = c := by aesop
    obtain ⟨c, hct, hcbyz⟩ := this
    rw [inv_mul_eq_iff_eq_mul] at hcbyz
    rw [hcbyz, smul_mul_assoc, mul_comm, ← smul_eq_mul]
    exact smul_mem_smul_finset ((mem_mulStab' ht).mp hct hbt)
end Finset
end
section
open Function MulAction
open scoped Pointwise
variable {α : Type*} [CommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}
namespace Finset
lemma mulStab_mul_ssubset_mulStab (hs₁ : (s ∩ a • C.mulStab).Nonempty)
    (ht₁ : (t ∩ b • C.mulStab).Nonempty) (hab : ¬(a * b) • C.mulStab ⊆ s * t) :
    (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊂ C.mulStab := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, mulStab_empty, smul_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab := by
    have hxymem : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
    apply subset_trans (mulStab_subset_div_right hxymem)
    have : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (x * y) • C.mulStab := by
      apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
      rw [smul_mul_smul_comm]
      rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x hx y hy
      rw [smul_mulStab hd, smul_mulStab hc, mem_mulStab hCne, ← smul_smul,
        (mem_mulStab hCne).mp hy, (mem_mulStab hCne).mp hx]
    apply subset_trans (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
  have : (a * b) • C.mulStab = (a * c * (b * d)) • C.mulStab := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
      mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
      smul_assoc, smul_mulStab hc, smul_mulStab hd]
  have hsub : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (a * b) • C.mulStab := by
    apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  have hxy : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
  refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_mulStab' ⟨x * y, hxy⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
  exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst
lemma mulStab_union (hs₁ : (s ∩ a • C.mulStab).Nonempty) (ht₁ : (t ∩ b • C.mulStab).Nonempty)
    (hab : ¬(a * b) • C.mulStab ⊆ s * t)
    (hC : Disjoint C (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))) :
    (C ∪ s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab =
      (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (mulStab_mul_ssubset_mulStab hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_mulStab_subset_mulStab_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_mulStab <| (hs₁.mul ht₁).mono subset_union_right).mp hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ C.mulStab by
    rw [(mem_mulStab hCne).mp hxC] at hx
    rw [mem_mulStab_iff_subset_smul_finset (hs₁.mul ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_mulStab_iff_smul_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => x • y • C.mulStab) ∩
        (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))).Nonempty := by
    have : (x • C.biUnion fun y => y • C.mulStab) = C.biUnion fun y => x • y • C.mulStab :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : (x * y) • C.mulStab ⊆ x • C := by
    rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact smul_finset_mulStab_subset hy
  have hxyC : Disjoint ((x * y) • C.mulStab) C := by
    convert disjoint_smul_finset_mulStab_mul_mulStab fun hxyC => _
    · exact C.mul_mulStab.symm
    rw [mul_mulStab] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : (x * y) • C.mulStab ⊆ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊂ (a * b) • C.mulStab by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [card_smul_finset]
  apply ssubset_of_subset_not_subset
  · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  · contrapose! hab
    exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)
lemma mul_aux1
    (ih : #(s' * (s' * t').mulStab) + #(t' * (s' * t').mulStab) ≤ #(s' * t') + #(s' * t').mulStab)
    (hconv : #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab)
    (hnotconv :
      #(C ∪ s' * t') + #(C ∪ s' * t').mulStab < #(s ∩ t) + #((s ∪ t) * (C ∪ s' * t').mulStab))
    (hCun : (C ∪ s' * t').mulStab = (s' * t').mulStab) (hdisj : Disjoint C (s' * t')) :
    (#((s ∪ t) * C.mulStab) - #((s ∪ t) * (s' * t').mulStab) : ℤ) <
      #C.mulStab - #(s' * (s' * t').mulStab) - #(t' * (s' * t').mulStab) := by
  set H := C.mulStab
  set H' := (s' * t').mulStab
  set C' := C ∪ s' * t'
  zify at hconv hnotconv ih
  calc
    (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = #H - #(s' * t') - #H' := by
      rw [card_union_of_disjoint hdisj, Int.natCast_add]
      abel
    _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [ih]
lemma disjoint_smul_mulStab (hst : s ⊆ t) (has : ¬a • s.mulStab ⊆ t) :
    Disjoint s (a • s.mulStab) := by
  suffices Disjoint (a • s.mulStab) (s * s.mulStab) by
    simpa [mul_comm, disjoint_comm, mulStab_mul]
  apply disjoint_smul_finset_mulStab_mul_mulStab
  rw [mul_comm, mulStab_mul]
  contrapose! has
  exact subset_trans has hst
lemma disjoint_mul_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a • C.mulStab))
    (hst : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
        #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) =
        #(a • C.mulStab \
            (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset
          (subset_trans (mul_subset_mul_left hst)
            (subset_trans (mul_subset_mul_right inter_subset_right) _)),
        card_smul_finset, Int.ofNat_sub]
      · apply le_trans (card_le_card (mul_subset_mul_left hst))
        apply
          le_trans (card_le_card inter_mul_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [smul_mul_assoc, mulStab_mul_mulStab, card_smul_finset]
      · simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      gcongr #?_
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose! hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose! hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd
lemma inter_mul_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
        #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
            #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
          #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
        #(a • C.mulStab \
            ((s ∩ a • C.mulStab ∪ t ∩ a • C.mulStab) *
              (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_smul_finset]
      · grw [union_mul, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (mul_subset_mul_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
        simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose! hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd
private lemma card_mul_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
    #(s' * t') + #s' < #(s * t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs
variable (s t)
theorem mul_kneser :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab)
      ≤ #(s * t) + #(s * t).mulStab := by
  set n : ℕ := #(s * t) + #s with hn
  clear_value n
  induction n using Nat.strong_induction_on generalizing α with | h n ih =>
  subst hn
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  obtain hstab | hstab := ne_or_eq (s * t).mulStab 1
  · have image_coe_mul :
      ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        s.image (↑) * t.image (↑) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      #(s * t).mulStab *
          (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) +
              #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
        #(s * t) by
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStab_mul_card_image_coe',
        card_mulStab_mul_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStab_card_mul_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_mul, mulStab_image_coe_quotient (hs.mul ht), mul_one,
        tsub_le_iff_right, card_one] using this
    rw [← image_coe_mul, card_mul_card_eq_mulStab_card_mul_coe]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((hs.mul ht).image _).card_pos <|
          Finset.one_lt_card.2 ((hs.mul ht).mulStab_nontrivial.2 hstab))
        card_image_le
  simp only [hstab, mul_one, card_one] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_mul, add_comm]
  have : b / a ∉ t.mulStab := by
    refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
    replace h := subset_mulStab_mul_right hs h
    rw [hstab, mem_one] at h
    exact h
  simp only [mem_mulStab' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := (a / c) • t with ht'
  clear_value t'
  rw [← inv_smul_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
  rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
    div_self', one_mul] at hbac
  rw [smul_finset_nonempty] at ht
  simp only [mul_smul_comm, mulStab_smul, card_smul_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
      subset_mul_left _ <| one_mem_mulStab.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => #C.mulStab) _ convergent_nonempty
  set H := C.mulStab with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : D.mulStab ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #D.mulStab) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStab.2 hC)
  · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
    exact hCstab.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ a • H with hs₁
  set s₂ := s ∩ b • H with hs₂
  set t₁ := t ∩ b • H with ht₁
  set t₂ := t ∩ a • H with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ s₁ * t₁
  set C₂ := C ∪ s₂ * t₂
  set H₁ := (s₁ * t₁).mulStab with hH₁
  set H₂ := (s₂ * t₂).mulStab
  have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
  have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStab hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStab hCst hab)
  have hst₁ : #(s₁ * t₁) + #s₁ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : #(s₂ * t₂) + #s₂ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : C₁.mulStab = H₁ := mulStab_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := mulStab_mul_ssubset_mulStab hs₁ne ht₁ne hab
  have aux1₁ :=
    mul_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, Int.natCast_nonneg #(t₁ * (s₁ * t₁).mulStab)]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      (#C.mulStab : ℤ) - #(t₁ * (s₁ * t₁).mulStab) ≤
        #((s ∪ t) * C.mulStab) - #((s ∪ t) * (s₁ * t₁).mulStab) := by
      simpa [union_comm, mul_comm s₁ t₁] using
        disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [mul_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg #(s₁ * (s₁ * t₁).mulStab)]
  have hC₂stab : C₂.mulStab = H₂ := mulStab_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := mulStab_mul_ssubset_mulStab hs₂ne ht₂ne (by rwa [mul_comm])
  have aux1₂ :=
    mul_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a • H) (b • H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  set S := a • H \ (s₁ ∪ t₂) with hS
  set T := b • H \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    (C.pairwiseDisjoint_smul_finset_mulStab (Set.mem_range_self _) (Set.mem_range_self _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ a • H \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ b • H \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s * t ∉ convergent := by
    apply hCmin (s * t)
    rw [hstab]
    refine (hC.mulStab_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
    simp only [one_subset, one_mem_mulStab, hC]
  simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 hC.one_mem_mulStab)
    · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (hs₁ne.mul ht₁ne).mulStab
  have hH₂ne : H₂.Nonempty := (hs₂ne.mul ht₂ne).mulStab
  have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_mul_right hH₁ne
  have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) <|
      Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) _
  have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
    calc
      (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₁ * t₁) := by
        have ih₁ :=
          (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₁ * t₁) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
    calc
      (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₂ * t₂) := by
        have ih₂ :=
          (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₂ * t₂) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
    grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
    grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]
end Finset
end
end

section
open Finset
open scoped Pointwise

namespace BookerResidues
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

private theorem double_le_of_dvd {x y : ℕ} (hlt : x < y) (hd : x ∣ y) : 2*x ≤ y := by
  obtain ⟨k, rfl⟩ := hd
  cases k with
  | zero => simp at hlt
  | succ k =>
    cases k with
    | zero => simp at hlt
    | succ k => nlinarith

theorem growth (S A : Finset G) (hS : S.Nonempty) (h1 : 1 ∈ A)
    (hgen : Subgroup.closure (A : Set G) = ⊤) (hne : S*A ≠ univ) :
    2*S.card + A.card ≤ 2*(S*A).card := by
  let B := S*A
  let J := B.mulStab
  have hB : B.Nonempty := hS.mul ⟨1, h1⟩
  have hj : (1 : G) ∈ J := hB.one_mem_mulStab
  have hsub : ¬ A ⊆ J := by
    intro hs
    have hc : Subgroup.closure (A : Set G) ≤ MulAction.stabilizer G (B : Set G) := by
      apply (Subgroup.closure_le _).2
      rw [← Finset.coe_mulStab hB]
      exact hs
    rw [hgen, top_le_iff] at hc
    apply hne
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨y, hy⟩ := hB.exists_mem
    have hxy : x/y ∈ J := by
      change x/y ∈ (B.mulStab : Set G)
      rw [Finset.coe_mulStab hB, hc]
      trivial
    simpa [smul_eq_mul] using (Finset.mem_mulStab' hB).mp hxy hy
  have ha : A ⊆ A*J := fun a hh => by simpa using Finset.mul_mem_mul hh hj
  have hs : S ⊆ S*J := fun x hh => by simpa using Finset.mul_mem_mul hh hj
  have hJ : J ⊆ A*J := fun x hh => by simpa using Finset.mul_mem_mul h1 hh
  have hlt : J.card < (A*J).card := by
    apply Finset.card_lt_card
    exact ssubset_of_subset_of_ne hJ fun heq => hsub (heq ▸ ha)
  have hdiv := Finset.card_mulStab_dvd_card_mul_mulStab A B
  have htwo := double_le_of_dvd hlt hdiv
  have hk : (S*J).card + (A*J).card ≤ B.card + J.card := Finset.mul_kneser S A
  have hs_card := Finset.card_le_card hs
  have ha_card := Finset.card_le_card ha
  change 2*S.card + A.card ≤ 2*B.card
  omega

theorem power_size (A : Finset G) (h1 : 1 ∈ A)
    (hgen : Subgroup.closure (A : Set G) = ⊤) (n : ℕ) (hne : A^n ≠ univ) :
    n*A.card + 2 ≤ 2*(A^n).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hne ⊢
    have hprev : A^n ≠ univ := by
      intro hall
      apply hne
      exact Finset.eq_univ_of_forall fun x => by
        have hx : x ∈ A^n := hall ▸ Finset.mem_univ x
        simpa using Finset.mul_mem_mul hx h1
    have hp : (A^n).Nonempty := ⟨1, by simpa using (Finset.pow_mem_pow h1 : (1:G)^n ∈ A^n)⟩
    have step := growth (A^n) A hp h1 hgen hne
    have prev := ih hprev
    rw [Nat.succ_mul]
    omega

theorem diameter (A : Finset G) (h1 : 1 ∈ A) (hgen : Subgroup.closure (A : Set G) = ⊤)
    (n : ℕ) (hn : 2*Fintype.card G ≤ n*A.card+1) : A^n = univ := by
  by_contra h
  have bound := power_size A h1 hgen n h
  have hc := Finset.card_le_univ (A^n)
  omega

end BookerResidues
end

section
open Finset
open scoped Pointwise
namespace BookerResidues
variable {G I : Type*} [CommGroup G] [DecidableEq G] [DecidableEq I]

def choices (f : I → G) (s : Finset I) : Finset G :=
  ∏ i ∈ s, ({1, f i} : Finset G)

omit [DecidableEq I] in
@[simp] theorem choices_empty (f : I → G) : choices f ∅ = 1 := by simp [choices]

theorem choices_insert (f : I → G) {i : I} {s : Finset I} (hi : i ∉ s) :
    choices f (insert i s) = choices f s * {1,f i} := by
  simp [choices, hi, mul_comm]

theorem choices_one (f : I → G) (s : Finset I) : 1 ∈ choices f s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [choices_insert f hi]
    simpa using Finset.mul_mem_mul ih (Finset.mem_insert_self 1 {f i})

theorem choices_step (f : I → G) {s : Finset I} {i : I} (h : i ∉ s) :
    choices f s ⊆ choices f (insert i s) := by
  rw [choices_insert f h]
  intro x hx
  simpa using Finset.mul_mem_mul hx (Finset.mem_insert_self 1 {f i})

theorem mem_choices (f : I → G) (s : Finset I) (x : G) :
    x ∈ choices f s ↔ ∃ t ⊆ s, ∏ i ∈ t, f i = x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [eq_comm]
  | insert i s hi ih =>
    rw [choices_insert f hi]
    constructor
    · rintro hx
      rcases Finset.mem_mul.mp hx with ⟨y, hy, z, hz, rfl⟩
      obtain ⟨t, ht, rfl⟩ := (ih y).mp hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨t, ht.trans (Finset.subset_insert _ _), by simp⟩
      · exact ⟨insert i t, Finset.insert_subset_insert _ ht,
           by rw [Finset.prod_insert (fun hi' => hi (ht hi')), mul_comm]⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases hit : i ∈ t
      · have hrest : t.erase i ⊆ s := by
          intro a ha
          exact (Finset.mem_insert.mp (ht (Finset.mem_of_mem_erase ha))).resolve_left
              (Finset.ne_of_mem_erase ha)
        have hmem := (ih _).mpr ⟨t.erase i, hrest, rfl⟩
        have htprod := Finset.prod_erase_mul t f hit
        exact htprod ▸ Finset.mul_mem_mul hmem (by simp : f i ∈ ({1,f i} : Finset G))
      · have hrest : t ⊆ s := by
          intro a ha
          exact (Finset.mem_insert.mp (ht ha)).resolve_left (fun e => hit (e ▸ ha))
        have hmem := (ih _).mpr ⟨t, hrest, rfl⟩
        simpa using Finset.mul_mem_mul hmem (Finset.mem_insert_self 1 {f i})

theorem short_choices (f : I → G) (s : Finset I) :
    ∃ t ⊆ s, choices f t = choices f s ∧ t.card+1 ≤ (choices f s).card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, by simp, rfl, by simp⟩
  | insert i s hi ih =>
    obtain ⟨t, hts, heq, hcard⟩ := ih
    by_cases h : choices f s = choices f (insert i s)
    · exact ⟨t, hts.trans (Finset.subset_insert _ _), heq.trans h, h ▸ hcard⟩
    · have hg := Finset.card_lt_card (ssubset_of_subset_of_ne (choices_step f hi) h)
      have hit : i ∉ t := fun hx => hi (hts hx)
      exact ⟨insert i t, Finset.insert_subset_insert _ hts,
        by rw [choices_insert f hit, choices_insert f hi, heq],
        by rw [Finset.card_insert_of_notMem hit]; omega⟩

end BookerResidues
end

section
open Finset
open scoped Pointwise
namespace BookerResidues
variable {G I : Type*} [CommGroup G] [DecidableEq G] [DecidableEq I]

private theorem jump_of_dvd {j a b : ℕ} (hlt : a < b) (ha : j ∣ a) (hb : j ∣ b) :
    a+j ≤ b := by
  have hd : j ∣ b-a := Nat.dvd_sub hb ha
  have h := Nat.le_of_dvd (by omega : 0 < b-a) hd
  omega

theorem choice_growth (f : I → G) (s : Finset I) : let J := (choices f s).mulStab
    ((s.filter fun i => f i ∉ J).card + 1) * J.card ≤ (choices f s).card := by
  classical
  let B := choices f s
  let J := B.mulStab
  change ((s.filter fun i => f i ∉ J).card + 1) * J.card ≤ B.card
  have hjoin {t : Finset I} (ht : t ⊆ s) :
      choices f t * choices f (s \ t) = B := by
    change (∏ i ∈ t, ({1, f i} : Finset G)) * (∏ i ∈ s \ t, ({1, f i} : Finset G)) = _
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset ht]
    rfl
  have bound (t : Finset I) (ht : t ⊆ s) : ((t.filter fun i => f i ∉ J).card + 1)*J.card ≤
      (choices f t * J).card := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      have hts := (Finset.insert_subset_iff.mp ht).2
      have pref := ih hts
      let P := choices f t * J
      let R := choices f (insert i t) * J
      have hsub : P ⊆ R := Finset.mul_subset_mul (choices_step f hi) Subset.rfl
      have he : R = P * {1, f i} := by
        dsimp [R,P]; rw [choices_insert f hi, mul_right_comm]
      by_cases hfin : f i ∈ J
      · have hbc := Finset.card_le_card hsub
        simpa [Finset.filter_insert, hfin, R, P] using (pref.trans hbc)
      · have hp : P.Nonempty := (show (choices f t).Nonempty from ⟨1, choices_one f t⟩).mul
              ((show B.Nonempty from ⟨1, choices_one f s⟩).mulStab)
        have hne : P ≠ R := by
          intro hpr
          apply hfin
          have hin : f i ∈ P.mulStab := by
            apply (Finset.mem_mulStab' hp).mpr
            intro y hy
            rw [smul_eq_mul, mul_comm]
            rw [hpr, he]
            exact Finset.mul_mem_mul hy (by simp)
          have hlast : P * choices f (s \ t) = B := by
            dsimp [P]; rw [mul_right_comm, hjoin hts]
            exact Finset.mul_mulStab _
          have hsuf : (choices f (s \ t)).Nonempty := ⟨1, choices_one f _⟩
          change f i ∈ B.mulStab
          rw [← hlast]
          exact Finset.subset_mulStab_mul_left hsuf hin
        have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne hsub hne)
        have hstep := jump_of_dvd hlt
          (Finset.card_mulStab_dvd_card_mul_mulStab (choices f t) B)
          (Finset.card_mulStab_dvd_card_mul_mulStab (choices f (insert i t)) B)
        rw [Finset.filter_insert, if_pos hfin]
        rw [Finset.card_insert_of_notMem (fun hh => hi (Finset.mem_filter.mp hh).1), Nat.succ_mul]
        exact (Nat.add_le_add_right pref _).trans hstep
  simpa [J, B] using bound s Subset.rfl

end BookerResidues
end

section
open Finset
open scoped Pointwise Classical
namespace BookerResidues
variable {G I : Type*} [CommGroup G] [Fintype G] [DecidableEq G] [DecidableEq I]

omit [Fintype G] [DecidableEq I] [DecidableEq G] in
noncomputable def outside (f : I → G) (s : Finset I) (J : Subgroup G) : Finset I :=
  s.filter fun i => f i ∉ J

theorem coset_cover (f : I → G) (s : Finset I)
    (h : ∀ J : Subgroup G, J ≠ ⊤ → J.index ≤ (outside f s J).card+1) :
    choices f s = univ := by
  classical
  let B := choices f s
  let J := MulAction.stabilizer G (B : Set G)
  have hB : B.Nonempty := ⟨1, choices_one f s⟩
  have hset : (B.mulStab : Set G) = (J : Set G) := Finset.coe_mulStab hB
  have hjcard : B.mulStab.card = Nat.card J := by
    calc _ = Nat.card ↥(B.mulStab : Set G) := by simp
         _ = _ := Nat.card_congr (Equiv.setCongr hset)
  have hbound := choice_growth f s
  change ((s.filter (fun i => f i ∉ B.mulStab)).card+1)*B.mulStab.card ≤ B.card at hbound
  have hfilt : s.filter (fun i => f i ∉ B.mulStab) = outside f s J := by
    ext i
    simp only [outside, Finset.mem_filter]
    change (i ∈ s ∧ f i ∉ (B.mulStab : Set G)) ↔ (i ∈ s ∧ f i ∉ (J : Set G))
    rw [hset]
  rw [hfilt,hjcard] at hbound
  by_cases hj : J = ⊤
  · apply Finset.eq_univ_of_forall
    intro x
    have hx : x ∈ B.mulStab := by
      change x ∈ (B.mulStab : Set G)
      rw [hset,hj]
      trivial
    simpa [smul_eq_mul] using (Finset.mem_mulStab' hB).mp hx (choices_one f s)
  · have hsize := Nat.mul_le_mul_right (Nat.card J) (h J hj)
    rw [Subgroup.index_mul_card, Nat.card_eq_fintype_card] at hsize
    change B = univ
    apply Finset.eq_univ_of_card
    have hc := Finset.card_le_univ B
    omega

end BookerResidues
end

section
open Finset
open scoped Pointwise
namespace BookerResidues
variable {G : Type*} [CommGroup G] [DecidableEq G] [Fintype G]

def pairStarts (Q : Finset G) (g : G) : Finset G := Q.filter fun a => g/a ∈ Q ∧ g/a ≠ a
def popular (Q : Finset G) (m : ℕ) : Finset G := insert 1 (univ.filter fun g => m < (pairStarts Q g).card)

theorem total_starts (Q : Finset G) : ∑ g : G, (pairStarts Q g).card = Q.card*(Q.card-1) := by
  classical
  have row (a : G) (ha : a ∈ Q) :
      ∑ g : G, (if g/a ∈ Q ∧ g/a ≠ a then 1 else 0 : ℕ) = Q.card-1 := by
    have he : univ.filter (fun g : G => g/a ∈ Q ∧ g/a ≠ a) = (Q.erase a).image (·*a) := by
      ext g
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase]
      constructor
      · rintro ⟨hm,hn⟩
        exact ⟨g/a, ⟨hn,hm⟩, div_mul_cancel _ _⟩
      · rintro ⟨b, ⟨hba,hb⟩, rfl⟩
        simpa using And.intro hb hba
    rw [← Finset.card_filter, he, Finset.card_image_of_injective _ (mul_left_injective a), Finset.card_erase_of_mem ha]
  simp only [pairStarts, Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl row]
  simp

theorem popular_count (Q : Finset G) (m : ℕ) :
    Q.card*(Q.card-1) ≤ (popular Q m).card*Q.card + Fintype.card G*m := by
  classical
  have each (g : G) : (pairStarts Q g).card ≤ (if g ∈ popular Q m then Q.card else 0)+m := by
    by_cases hg : g ∈ popular Q m
    · simp only [hg, if_true]
      exact (Finset.card_filter_le _ _).trans (Nat.le_add_right _ _)
    · have hle : (pairStarts Q g).card ≤ m := by
        by_contra! h
        exact hg (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))
      simpa [hg] using hle
  rw [← total_starts]
  calc _ ≤ _ := Finset.sum_le_sum (fun g _ => each g)
       _ = _ := by simp [Finset.sum_add_distrib]

omit [Fintype G] in
theorem choose_pair (Q T : Finset G) (g : G) (h : 2*T.card < (pairStarts Q g).card) :
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ a ∉ T ∧ b ∉ T ∧ a*b=g := by
  classical
  let B := T.image (g/·)
  have small : (T ∪ B).card ≤ 2*T.card := by
    have h₁ := Finset.card_union_le T B
    have h₂ : B.card ≤ T.card := Finset.card_image_le
    omega
  obtain ⟨a, ha, hnot⟩ := Finset.not_subset.mp (fun hs => h.not_ge ((Finset.card_le_card hs).trans small))
  have hh := Finset.mem_filter.mp ha
  have hat : a ∉ T := fun e => hnot (Finset.mem_union_left _ e)
  have hbt : g/a ∉ T := by
    intro hb
    apply hnot ∘ Finset.mem_union_right _
    exact Finset.mem_image.mpr ⟨g/a, hb, by simp⟩
  exact ⟨a,hh.1,g/a,hh.2.1,Ne.symm hh.2.2,hat,hbt,by simp⟩

end BookerResidues
end

section
open Finset
open scoped Pointwise Classical
namespace BookerResidues
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

theorem in_power_of_mem_closure (A : Finset G) (h1 : 1 ∈ A) {g : G}
    (hg : g ∈ Subgroup.closure (A : Set G)) (n : ℕ)
    (hn : 2*Fintype.card G ≤ n*A.card+1) : g ∈ A^n := by
  classical
  let H := Subgroup.closure (A : Set G)
  let D : Finset H := univ.filter (fun y : H => (y:G) ∈ A)
  have him : D.image H.subtype = A := by
    ext a
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hy).2
    · intro ha
      let y : H := ⟨a, Subgroup.subset_closure ha⟩
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have hset : H.subtype '' (D : Set H) = (A : Set G) := by
    simpa using congrArg (fun F : Finset G => (F : Set G)) him
  have hgen : Subgroup.closure (D : Set H) = ⊤ := by
    apply Subgroup.map_injective H.subtype_injective
    rw [MonoidHom.map_closure, ← H.subtype.range_eq_map, H.range_subtype, hset]
  have hcard : D.card = A.card := by
    rw [← him, Finset.card_image_of_injective _ H.subtype_injective]
  have hsmall := Fintype.card_le_of_injective H.subtype H.subtype_injective
  have hd : D^n = univ := diameter D (mem_filter.mpr ⟨mem_univ _,h1⟩) hgen n (by rw [hcard]; omega)
  have hm : (⟨g,hg⟩ : H) ∈ D^n := hd ▸ mem_univ _
  have hy := mem_image_of_mem H.subtype hm
  rwa [Finset.image_pow,him] at hy

theorem realize_power (Q : Finset G) (m n : ℕ) (T : Finset G) (g : G)
    (h : g ∈ popular Q m ^ n) (room : 2*(T.card+2*n) ≤ m) :
    ∃ U ⊆ Q, Disjoint T U ∧ U.card ≤ 2*n ∧ ∏ u ∈ U, u = g := by
  classical
  induction n generalizing g with
  | zero =>
    simp only [pow_zero, Finset.mem_one] at h
    exact ⟨∅, empty_subset _, by simp, by simp, by simpa using h.symm⟩
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp h
    obtain ⟨U,hU,ht,hc,he⟩ := ih y hy (by omega)
    rcases mem_insert.mp hz with rfl | hpop
    · exact ⟨U,hU,ht,by omega,by simpa using he⟩
    · have cardb := Finset.card_union_le T U
      have hlarge : 2*(T ∪ U).card < (pairStarts Q z).card := by
        have hx := (mem_filter.mp hpop).2
        omega
      obtain ⟨a,ha,b,hb,hab,hax,hbx,heq⟩ := choose_pair Q (T ∪ U) z hlarge
      simp only [mem_union, not_or] at hax hbx
      refine ⟨insert a (insert b U), Finset.insert_subset ha (Finset.insert_subset hb hU), ?_, ?_, ?_⟩
      · simp [Finset.disjoint_insert_right, hax.1, hbx.1, ht]
      · rw [card_insert_of_notMem (by simp [hab,hax.2]), card_insert_of_notMem hbx.2]
        omega
      · rw [prod_insert (by simp [hab,hax.2]), prod_insert hbx.2, he, ←heq]
        ac_rfl
end BookerResidues
end

section
open Finset
open scoped Pointwise Classical
namespace BookerResidues
variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

theorem subset_products (Q : Finset G) (m n : ℕ) (A := popular Q m)
    (hA : A = popular Q m := by rfl)
    (hd : 2*Fintype.card G ≤ n*A.card+1)
    (room : 2*((Subgroup.closure (A : Set G)).index-1+2*n) ≤ m)
    (hout : ∀ J : Subgroup G, Subgroup.closure (A : Set G) ≤ J → J ≠ ⊤ →
      J.index ≤ (outside id Q J).card+1) :
    choices id Q = univ := by
  classical
  let H := Subgroup.closure (A : Set G)
  let proj := QuotientGroup.mk' H
  have cover : choices proj Q = univ := by
    apply coset_cover
    intro K hK
    have hindex := K.index_comap_of_surjective (QuotientGroup.mk'_surjective H)
    have proper : K.comap proj ≠ ⊤ := by
      intro he
      have htop : (K.comap proj).index = 1 := Subgroup.index_eq_one.mpr he
      exact hK (Subgroup.index_eq_one.mp (hindex ▸ htop))
    have inc : H ≤ K.comap proj := by
      intro x hx
      change proj x ∈ K
      have ho : proj x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [ho]; exact K.one_mem
    have h := hout (K.comap proj) inc proper
    have ho : outside id Q (K.comap proj) = outside proj Q K := by
      ext i; simp [outside, Subgroup.mem_comap]
    rw [ho] at h
    exact hindex ▸ h
  obtain ⟨t,ht,htc,htn⟩ := short_choices proj Q
  rw [cover, card_univ, ← Nat.card_eq_fintype_card, ← H.index_eq_card] at htn
  apply eq_univ_of_forall
  intro x
  have hx : proj x ∈ choices proj t := by rw [htc, cover]; exact mem_univ _
  obtain ⟨v,hv,hve⟩ := (mem_choices proj t _).mp hx
  let w := ∏ z ∈ v, z
  have hcw : proj w = proj x := by simpa [w,proj] using hve
  have hm : x/w ∈ H := (QuotientGroup.eq_one_iff (x/w)).mp (by
    change proj (x/w) = 1
    simp [map_div, hcw])
  have h1 : 1 ∈ A := hA ▸ mem_insert_self _ _
  have hp := in_power_of_mem_closure A h1 hm n hd
  rw [hA] at hp
  have hvc := card_le_card hv
  have hroom : 2*(v.card+2*n) ≤ m := by
    change 2*(H.index-1+2*n) ≤ m at room
    omega
  obtain ⟨U,hU,hdis,_,hprod⟩ := realize_power Q m n v (x/w) hp hroom
  apply (mem_choices id Q x).mpr
  refine ⟨v ∪ U, Finset.union_subset (hv.trans ht) hU, ?_⟩
  rw [Finset.prod_union hdis]
  change w * (∏ u ∈ U, u) = x
  rw [hprod, mul_comm, div_mul_cancel]

end BookerResidues
end

section
open Finset
namespace BookerResidues
def sift (s : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun a => ∀ r ∈ s, ¬ r ∣ a)

@[simp] theorem mem_sift {s : Finset ℕ} {N n : ℕ} :
    n ∈ sift s N ↔ 1 ≤ n ∧ n ≤ N ∧ ∀ r ∈ s, ¬r ∣ n := by
  simp only [sift, mem_filter, mem_Icc, and_assoc]

theorem sift_insert {s : Finset ℕ} {q : ℕ} (hq : q.Prime) (hqs : q ∉ s)
    (hs : ∀ r ∈ s, Nat.Prime r) (N : ℕ) :
    (sift (insert q s) N).card + (sift s (N/q)).card = (sift s N).card := by
  have hkeep : (sift s N).filter (fun n => ¬q ∣ n) = sift (insert q s) N := by
    ext x
    simp [and_comm, and_left_comm]
  have hdiv : (sift s N).filter (fun n => q ∣ n) = (sift s (N/q)).image (q*·) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx, d, rfl⟩ := mem_filter.mp hx
      obtain ⟨hpos, hb, hn⟩ := mem_sift.mp hx
      apply mem_image.mpr
      refine ⟨d, mem_sift.mpr ⟨?_, (Nat.le_div_iff_mul_le hq.pos).mpr (by simpa [mul_comm] using hb), ?_⟩, rfl⟩
      · exact Nat.pos_of_ne_zero (fun he => by simp [he] at hpos)
      · intro r hr hd
        exact hn r hr (dvd_mul_of_dvd_right hd q)
    · intro hx
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
      obtain ⟨hpos,hb,hn⟩ := mem_sift.mp hd
      refine mem_filter.mpr ⟨mem_sift.mpr ⟨Nat.mul_pos hq.pos hpos, ?_, ?_⟩, dvd_mul_right _ _⟩
      · simpa [mul_comm] using (Nat.le_div_iff_mul_le hq.pos).mp hb
      · intro r hr hd
        obtain h | h := (hs r hr).dvd_mul.mp hd
        · exact hqs (((Nat.prime_dvd_prime_iff_eq (hs r hr) hq).mp h) ▸ hr)
        · exact hn r hr h
  have hx := Finset.card_filter_add_card_filter_not (s := sift s N) (p := fun n => q ∣ n)
  rw [hkeep, hdiv, Finset.card_image_of_injective _ (mul_right_injective₀ hq.ne_zero)] at hx
  omega

noncomputable def dens (s : Finset ℕ) : ℝ := ∏ q ∈ s, (1-(q:ℝ)⁻¹)
noncomputable def cost (s : Finset ℕ) : ℝ := ∏ q ∈ s, (1+(Real.sqrt q)⁻¹)

theorem sift_error (s : Finset ℕ) (hs : ∀ r ∈ s, Nat.Prime r) (x : ℝ) (hx : 0 ≤ x) :
    |((sift s ⌊x⌋₊).card : ℝ) - x * dens s| ≤ Real.sqrt x * cost s := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have hf : ((sift ∅ ⌊x⌋₊).card : ℝ) = (⌊x⌋₊ : ℝ) := by simp [sift]
    rw [hf]
    simp only [dens, cost, prod_empty, mul_one]
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
    by_cases h : 1 ≤ x
    · have hr : 1 ≤ Real.sqrt x := (Real.one_le_sqrt).mpr h
      linarith [Nat.lt_floor_add_one x]
    · have hr := Real.sq_sqrt hx
      have hz := Real.sqrt_nonneg x
      have hf0 : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [hf0]; push_cast
      nlinarith
  | insert q s hqs ih =>
    have hq := hs q (mem_insert_self _ _)
    have hsp : ∀ r ∈ s, Nat.Prime r := fun r hr => hs r (mem_insert_of_mem hr)
    have hqpos : (0:ℝ) < q := by exact_mod_cast hq.pos
    have h₁ := ih hsp x hx
    have h₂ := ih hsp (x/q) (div_nonneg hx hqpos.le)
    rw [Nat.floor_div_natCast] at h₂
    have hcard : ((sift (insert q s) ⌊x⌋₊).card : ℝ) + (sift s (⌊x⌋₊/q)).card =
        (sift s ⌊x⌋₊).card := by exact_mod_cast sift_insert hq hqs hsp ⌊x⌋₊
    have he : ((sift (insert q s) ⌊x⌋₊).card : ℝ) - x * dens (insert q s) =
        (((sift s ⌊x⌋₊).card : ℝ) - x*dens s) -
        (((sift s (⌊x⌋₊/q)).card : ℝ) - (x/q)*dens s) := by
      simp only [dens, prod_insert hqs, div_eq_mul_inv] at *
      linear_combination hcard
    rw [he]
    calc _ ≤ |((sift s ⌊x⌋₊).card : ℝ) - x*dens s| +
            |((sift s (⌊x⌋₊/q)).card : ℝ) - (x/q)*dens s| := abs_sub _ _
         _ ≤ _ := add_le_add h₁ h₂
         _ = _ := by rw [Real.sqrt_div hx]; simp [cost, hqs, div_eq_mul_inv]; ring
end BookerResidues
end

section
open Finset
open scoped Pointwise
namespace BookerResidues

def bits (N : ℕ) := Nat.log 2 N + 1

theorem prime_count_lower {N : ℕ} (hN : 0 < N) : N ≤ bits N * ((Nat.primesLE N).card+1) := by
  let L := bits N
  let K := (Nat.primesLE N).card
  have hl : N < 2^L := Nat.lt_pow_succ_log_self (by decide) _
  have hlcm : Nat.lcmUpto N ≤ N^K := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    calc _ ≤ ∏ _p ∈ Nat.primesLE N, N := Finset.prod_le_prod' (fun p _ => Nat.pow_log_le_self p hN.ne')
         _ = _ := by simp [K]
  have hpow : (2:ℕ)^N ≤ 2^(L*(K+1)) := calc
    _ ≤ (N+1)*Nat.lcmUpto N := Chebyshev.two_pow_le_mul_lcmUpto N
    _ ≤ 2^L*(2^L)^K := Nat.mul_le_mul hl (hlcm.trans (Nat.pow_le_pow_left hl.le _))
    _ = _ := by rw [Nat.mul_add_one, pow_add, pow_mul, mul_comm]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

theorem cubic_threshold (N : ℕ) (hN : 2^21 ≤ N) :
    100 * (bits N)^3 + 20*bits N ≤ N := by
  have hlog : 21 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) hN
  have aux (j : ℕ) : 100*(22+j)^3 + 20*(22+j) ≤ 2^(21+j) := by
    induction j with
    | zero => decide
    | succ j ih =>
      change _ ≤ 2^(21+j+1)
      have hs : 100*(22+(j+1))^3 + 20*(22+(j+1)) ≤
          2*(100*(22+j)^3+20*(22+j)) := by ring_nf; omega
      exact hs.trans (by rw [pow_succ 2 (21+j)]; simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 ih)
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hlog
  have h := Nat.pow_log_le_self 2 (x := N) (by omega)
  rw [hi] at h
  have he : bits N = 22+i := by unfold bits; omega
  rw [he]; exact (aux i).trans h

theorem popular_size_arithmetic {N L K a : ℕ} (hL : 0 < L)
    (hN : 100*L^3+20*L ≤ N) (hK : N ≤ L*(K+1))
    (hcount : K*(K-1) ≤ a*K + N*(15*L)) :
    5*N ≤ 6*L*a := by
  have hk : 100*L^2+19 ≤ K := by
    by_contra! hn
    have h := Nat.mul_le_mul_left L (show K+1 ≤ 100*L^2+19 by omega)
    nlinarith
  have hk1 : 1 ≤ K := by omega
  have hk' : K-1+1=K := Nat.sub_add_cancel hk1
  have hpow : 90*L^2*(K+1) < K*(K-10) := by
    have h1 := Nat.mul_le_mul_right K hk
    have h2 := Nat.mul_le_mul_right (L^2) (by omega : 10 ≤ K)
    have h3 : K-10+10=K := Nat.sub_add_cancel (by omega)
    nlinarith [congrArg (fun z:ℕ => K*z) h3]
  by_contra! hh
  have ha : 6*a < 5*(K+1) := by
    by_contra! hn
    nlinarith [Nat.mul_le_mul_left L hn]
  have hm := Nat.mul_le_mul_right K (show 6*a+1 ≤ 5*(K+1) by omega)
  have hn := Nat.mul_le_mul_right (15*L) hK
  have ht : K-10+10=K := Nat.sub_add_cancel (by omega)
  nlinarith [congrArg (fun z:ℕ => K*z) hk', congrArg (fun z:ℕ => K*z) ht]

end BookerResidues
end

section
open Finset
open scoped Pointwise Classical
namespace BookerResidues
variable (p : ℕ) [Fact p.Prime]
abbrev UnitsP := (ZMod p)ˣ
def repr (x : UnitsP p) : ℕ := (x : ZMod p).val
noncomputable def liftNat (n : ℕ) : UnitsP p := if h : (n : ZMod p) = 0 then 1 else Units.mk0 _ h
noncomputable def primeUnits : Finset (UnitsP p) := univ.filter fun x => (repr p x).Prime

theorem repr_injective : Function.Injective (repr p) := fun _ _ h =>
  Units.ext (ZMod.val_injective p h)

theorem repr_lt (x : UnitsP p) : repr p x < p := ZMod.val_lt _
theorem cast_repr (x : UnitsP p) : ((repr p x : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val _

theorem lift_cast {n : ℕ} (hn : 0<n) (hb : n<p) : (liftNat p n : ZMod p) = n := by
  have hz : (n:ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hn hb
  simp [liftNat, hz]

theorem lift_repr {n : ℕ} (hn : 0<n) (hb : n<p) : repr p (liftNat p n) = n := by
  simp [repr, lift_cast p hn hb, ZMod.val_natCast_of_lt hb]

theorem prime_chart :
    (primeUnits p).image (repr p) = Nat.primesLE (p-1) := by
  ext n
  rw [Finset.mem_image, Nat.mem_primesLE]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h₁ := (Finset.mem_filter.mp hx).2
    have h₂ := repr_lt p x
    exact ⟨by omega,h₁⟩
  · rintro ⟨hb,hp⟩
    have hlt : n<p := by have := (Fact.out (p:=p.Prime)).pos; omega
    refine ⟨liftNat p n, mem_filter.mpr ⟨mem_univ _,?_⟩, lift_repr p hp.pos hlt⟩
    simpa [lift_repr p hp.pos hlt] using hp

theorem units_size : Fintype.card (UnitsP p) = p-1 := by
  rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]

theorem witness_of_cover (h : choices id (primeUnits p) = univ) :
    ∃ u : ℕ, Squarefree u ∧ (∀ r ∈ u.primeFactors, r<p) ∧ p ∣ u+1 := by
  have hx : (-1 : UnitsP p) ∈ choices id (primeUnits p) := h ▸ mem_univ _
  obtain ⟨s, hs, he⟩ := (mem_choices id (primeUnits p) _).mp hx
  let t := s.image (repr p)
  have ht : t ⊆ Nat.primesLE (p-1) := (prime_chart p) ▸ Finset.image_subset_image hs
  have htprime : ∀ r ∈ t, Nat.Prime r := fun r hr => Nat.prime_of_mem_primesLE (ht hr)
  let u := ∏ r ∈ t, r
  have hd : u ∣ primorial (p-1) := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_dvd_prod_of_subset _ _ _ ht
  refine ⟨u, (squarefree_primorial _).squarefree_of_dvd hd, ?_, ?_⟩
  · intro r hr
    have hp := Nat.le_of_mem_primesLE (ht ((Nat.primeFactors_prod htprime) ▸ hr))
    have := (Fact.out (p:=p.Prime)).pos
    omega
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hz : (u : ZMod p) = -1 := by
      simp only [u,t,Finset.prod_image (repr_injective p).injOn, Nat.cast_prod, cast_repr]
      simpa using congrArg (fun z : UnitsP p => (z : ZMod p)) he
    push_cast; rw [hz]; ring

end BookerResidues
end

section
open Finset
open scoped Pointwise Classical
namespace BookerResidues
variable (p : ℕ) [Fact p.Prime]

theorem from_factors (J : Subgroup (UnitsP p)) (n : ℕ) (hn : 0<n) (hb : n<p)
    (h : ∀ r, r.Prime → r ∣ n → liftNat p r ∈ J) : liftNat p n ∈ J := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ha : n=1
    · subst n
      have he : liftNat p 1 = 1 := Units.ext (by simpa using lift_cast p hn hb)
      rw [he]; exact J.one_mem
    · let q := n.minFac
      have hq : q.Prime := Nat.minFac_prime ha
      have hd : q ∣ n := Nat.minFac_dvd n
      have hqn := Nat.le_of_dvd hn hd
      have he := Nat.div_mul_cancel hd
      have hsmall : n/q < n := Nat.div_lt_self hn hq.one_lt
      have hpos := Nat.div_pos hqn hq.pos
      have hc := ih (n/q) hsmall hpos (by omega) (fun r hr hrd => h r hr (hrd.trans (Nat.div_dvd_of_dvd hd)))
      have hqJ := h q hq hd
      have heq : liftNat p n = liftNat p (n/q) * liftNat p q := by
        apply Units.ext
        rw [Units.val_mul, lift_cast p hn hb, lift_cast p hpos (by omega), lift_cast p hq.pos (by omega)]
        rw [← Nat.cast_mul, he]
      rw [heq]; exact J.mul_mem hc hqJ

noncomputable def excluded (J : Subgroup (UnitsP p)) := (outside id (primeUnits p) J).image (repr p)

theorem excluded_prime (J : Subgroup (UnitsP p)) : ∀ r ∈ excluded p J, Nat.Prime r := by
  rintro r hr
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hr
  have h := (mem_filter.mp hg).1
  exact (mem_filter.mp h).2

theorem sift_in_subgroup (J : Subgroup (UnitsP p)) :
    (sift (excluded p J) (p-1)).card ≤ Nat.card J := by
  classical
  let R := sift (excluded p J) (p-1)
  have pp := (Fact.out (p:=p.Prime)).pos
  have ok {n : ℕ} (hn : n∈R) : 0<n ∧ n<p := by
    have := mem_sift.mp hn
    omega
  have maps : R.image (liftNat p) ⊆ (J : Set (UnitsP p)).toFinset := by
    intro g hg
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
    apply Set.mem_toFinset.mpr
    apply from_factors p J n (ok hn).1 (ok hn).2
    intro r hr hd
    by_contra hbad
    have hsmall := (Nat.le_of_dvd (ok hn).1 hd).trans_lt (ok hn).2
    have hval := lift_repr p hr.pos hsmall
    apply (mem_sift.mp hn).2.2 r _ hd
    apply mem_image.mpr
    refine ⟨liftNat p r, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hbad⟩,hval⟩
    rwa [hval]
  have hinj : (↑R : Set ℕ).InjOn (liftNat p) := by
    intro n hn a ha he
    have hh := congrArg (repr p) he
    rwa [lift_repr p (ok hn).1 (ok hn).2, lift_repr p (ok ha).1 (ok ha).2] at hh
  have hc := card_le_card maps
  rw [card_image_of_injOn hinj] at hc
  simpa [R,Nat.card_eq_fintype_card] using hc

end BookerResidues
end

section
open Finset
open scoped Pointwise Classical
namespace BookerResidues

def roughBound (N L : ℕ) : Prop :=
  ∀ e : ℕ, 2 ≤ e → 5*e ≤ 6*L → ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) →
    s.card+2 ≤ e → N < e*(sift s N).card

theorem all_residues (p : ℕ) [Fact p.Prime] (hp : 2^21 ≤ p-1)
    (hrough : roughBound (p-1) (bits (p-1))) : choices id (primeUnits p) = univ := by
  classical
  let N := p-1
  let L := bits N
  let Q := primeUnits p
  let A := popular Q (15*L)
  let H := Subgroup.closure (A : Set (UnitsP p))
  have hL : 0<L := Nat.succ_pos _
  have hN : 0<N := by dsimp [N]; omega
  have hK : Q.card = (Nat.primesLE N).card := by
    rw [← prime_chart p, card_image_of_injective _ (repr_injective p)]
  have cardU : Fintype.card (UnitsP p) = N := units_size p
  have cnt := popular_count Q (15*L)
  rw [cardU] at cnt
  have low : N ≤ L*(Q.card+1) := by rw [hK]; exact prime_count_lower hN
  have ha := popular_size_arithmetic hL (cubic_threshold N hp) low cnt
  change 5*N ≤ 6*L*A.card at ha
  have ha0 : 0<A.card := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at ha; omega
  have smallindex (J : Subgroup (UnitsP p)) (inc : H ≤ J) : 5*J.index ≤ 6*L := by
    have haJ : A ⊆ (J : Set (UnitsP p)).toFinset := fun _ h =>
      Set.mem_toFinset.mpr (inc (Subgroup.subset_closure h))
    have hc : A.card ≤ Nat.card J := by simpa [Nat.card_eq_fintype_card] using card_le_card haJ
    have he := Nat.mul_le_mul_left J.index hc
    rw [Subgroup.index_mul_card, Nat.card_eq_fintype_card, cardU] at he
    by_contra! hcontr
    have hh := Nat.mul_lt_mul_of_pos_right hcontr ha0
    nlinarith
  apply subset_products Q (15*L) (3*L) A rfl
  · rw [cardU]
    nlinarith
  · have hi := smallindex H le_rfl
    change 2*(H.index-1+2*(3*L)) ≤ 15*L
    omega
  · intro J hle hn
    by_contra! hfail
    have he₂ : 2 ≤ J.index := J.one_lt_index_of_ne_top hn
    have he₆ := smallindex J hle
    have hj := hrough J.index he₂ he₆ (excluded p J) (excluded_prime p J)
      (by simp only [excluded, card_image_of_injective _ (repr_injective p)]; change (outside id Q J).card+2 ≤ J.index; omega)
    have hcard := Nat.mul_le_mul_left J.index (sift_in_subgroup p J)
    rw [Subgroup.index_mul_card, Nat.card_eq_fintype_card, cardU] at hcard
    omega

end BookerResidues
end

section
open Finset
namespace BookerResidues
private theorem split_product (s t : Finset ℕ) (f : ℕ → ℝ) :
    (∏ a ∈ s \ t, f a) * (∏ a ∈ s ∩ t, f a) = ∏ a ∈ s, f a := by
  rw [← Finset.prod_union (by exact Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2 : Disjoint (s \ t) (s ∩ t)), sdiff_union_inter]

theorem product_low {s t : Finset ℕ} {f : ℕ → ℝ} {c : ℝ} (hcard : s.card ≤ t.card)
    (hc : 0≤c) (hc1 : c≤1) (hf : ∀ x ∈ s ∪ t, 0≤f x)
    (hLeft : ∀ x ∈ s \ t, c≤f x) (hRight : ∀ x ∈ t \ s, f x≤c) :
    ∏ x ∈ t, f x ≤ ∏ x ∈ s, f x := by
  have hc₀ : (s \ t).card ≤ (t \ s).card := by simp only [card_sdiff]; rw [inter_comm]; omega
  have h₁ : (∏ x ∈ t \ s, f x) ≤ c^(t \ s).card := by
    simpa using Finset.prod_le_prod (fun x hx => hf x (mem_union_right _ (mem_sdiff.mp hx).1)) hRight
  have h₂ : c^(s \ t).card ≤ ∏ x ∈ s \ t, f x := by
    simpa using Finset.prod_le_prod (fun _ _ => hc) hLeft
  have hcomp := h₁.trans ((pow_le_pow_of_le_one hc hc1 hc₀).trans h₂)
  rw [← split_product t s, ←split_product s t]
  rw [inter_comm t s]
  exact mul_le_mul_of_nonneg_right hcomp (prod_nonneg fun x hx => hf x (mem_union_left _ (mem_inter.mp hx).1))

theorem product_high {s t : Finset ℕ} {f : ℕ → ℝ} {c : ℝ} (hcard : s.card ≤ t.card)
    (hc : 1≤c) (hf : ∀ x ∈ s ∪ t, 0≤f x)
    (hLeft : ∀ x ∈ s \ t, f x≤c) (hRight : ∀ x ∈ t \ s, c≤f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  have hc₀ : (s \ t).card ≤ (t \ s).card := by simp only [card_sdiff]; rw [inter_comm]; omega
  have h₁ : (∏ x ∈ s \ t, f x) ≤ c^(s \ t).card := by
    simpa using Finset.prod_le_prod (fun x hx => hf x (mem_union_left _ (mem_sdiff.mp hx).1)) hLeft
  have h₂ : c^(t \ s).card ≤ ∏ x ∈ t \ s, f x := by
    simpa using Finset.prod_le_prod (fun _ _ => (by linarith : 0≤c)) hRight
  have hcomp := h₁.trans ((pow_le_pow_right₀ hc hc₀).trans h₂)
  rw [← split_product t s, ←split_product s t, inter_comm t s]
  exact mul_le_mul_of_nonneg_right hcomp (prod_nonneg fun x hx => hf x (mem_union_left _ (mem_inter.mp hx).1))

private theorem dens_pos {q:ℕ} (hq : 1≤q) : 0 ≤ (1:ℝ)-(q:ℝ)⁻¹ := by
  have hh : (1:ℝ) ≤ q := by exact_mod_cast hq
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hh)

private theorem dens_mono {a b : ℕ} (ha : 0<a) (hb : a≤b) :
    (1:ℝ)-(a:ℝ)⁻¹ ≤ 1-(b:ℝ)⁻¹ := by
  have hpos : (0:ℝ)<a := by exact_mod_cast ha
  have hle : (a:ℝ)≤b := by exact_mod_cast hb
  exact sub_le_sub_left (inv_anti₀ hpos hle) _

theorem worst_primes (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) (u : ℕ) (hu : 1≤u)
    (hc : s.card ≤ (Nat.primesBelow u).card) :
    dens (Nat.primesBelow u) ≤ dens s ∧ cost s ≤ cost (Nat.primesBelow u) := by
  let t := Nat.primesBelow u
  have hq {a : ℕ} (h : a ∈ s ∪ t) : Nat.Prime a := by
    rcases mem_union.mp h with h | h
    · exact hs _ h
    · exact (Nat.mem_primesBelow.mp h).2
  have hl {a} (ha : a ∈ s \ t) : u ≤ a := by
    have ⟨ham,han⟩ := mem_sdiff.mp ha
    exact le_of_not_gt fun e => han (Nat.mem_primesBelow.mpr ⟨e,hs _ ham⟩)
  have hr {a} (ha : a ∈ t \ s) : a ≤ u := (Nat.mem_primesBelow.mp (mem_sdiff.mp ha).1).1.le
  constructor
  · apply product_low (c:=1-(u:ℝ)⁻¹) hc (dens_pos hu) (sub_le_self _ (by positivity))
        (fun a ha => dens_pos (hq ha).one_le)
    · exact fun a ha => dens_mono hu (hl ha)
    · exact fun a ha => dens_mono (Nat.prime_of_mem_primesBelow (mem_sdiff.mp ha).1).pos (hr ha)
  · have cm {a b : ℕ} (h : 0<a) (hb : a≤b) :
        (1:ℝ)+(Real.sqrt b)⁻¹ ≤ 1+(Real.sqrt a)⁻¹ := by
      gcongr
    apply product_high (c:=1+(Real.sqrt u)⁻¹) hc (le_add_of_nonneg_right (by positivity)) (fun _ _ => by positivity)
    · exact fun a ha => cm hu (hl ha)
    · exact fun a ha => cm (Nat.prime_of_mem_primesBelow (mem_sdiff.mp ha).1).pos (hr ha)

end BookerResidues
end

section
open Finset
namespace BookerResidues
def cutoff (e : ℕ) : ℕ := ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433] : List ℕ)[e-2]?.getD 2
def boundN (e : ℕ) := max (2^21) (2^((5*e+5)/6-1))
def ratD (t : Finset ℕ) : ℚ := ∏ q ∈ t, (1-(q:ℚ)⁻¹)
def ratC (t : Finset ℕ) : ℚ := ∏ q ∈ t, (1+32/(Nat.sqrt (1024*q):ℚ))

theorem small_table : ∀ a : Fin 84, 2 ≤ a.val →
    let e := a.val
    let t := Nat.primesBelow (cutoff e)
    1 ≤ cutoff e ∧ e-2 ≤ t.card ∧ 0 < (e:ℚ)*ratD t-1 ∧
      ((e:ℚ)*ratC t)^2 < (boundN e:ℚ)*((e:ℚ)*ratD t-1)^2 := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

theorem cast_ratD (t : Finset ℕ) : (ratD t : ℝ) = dens t := by simp [ratD,dens]

theorem cost_le_ratC {t : Finset ℕ} (ht : ∀ q ∈ t, 0<q) : cost t ≤ (ratC t : ℝ) := by
  simp only [cost,ratC, Rat.cast_prod,Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_natCast, Rat.cast_ofNat]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro q hq
  apply add_le_add_right
  have hqpos := ht q hq
  have hf : 1≤Nat.sqrt (1024*q) := Nat.le_sqrt.mpr (by omega)
  have hfr : (0:ℝ) < Nat.sqrt (1024*q) := by exact_mod_cast hf
  have hs := Nat.sqrt_le (1024*q)
  have hs' : ((Nat.sqrt (1024*q):ℕ):ℝ)^2 ≤ 1024*(q:ℝ) := by exact_mod_cast (by simpa [pow_two] using hs : (Nat.sqrt (1024*q))^2 ≤ 1024*q)
  have hqr : 0<(q:ℝ) := by exact_mod_cast hqpos
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hqr) hfr).mpr
  nlinarith [Real.sq_sqrt hqr.le,Real.sqrt_nonneg (q:ℝ)]

theorem min_bound {e N : ℕ} (hN : 2^21 ≤ N) (he : 5*e ≤ 6*bits N) : boundN e ≤ N := by
  apply max_le hN
  have h : (5*e+5)/6-1 ≤ Nat.log 2 N := by unfold bits at he; omega
  exact (Nat.pow_le_pow_right (by decide) h).trans (Nat.pow_log_le_self _ (by omega))

theorem count_of_gap {N e : ℕ} {s : Finset ℕ} (hN : 0<N) (he : 0<e) (hs : ∀ q ∈ s, q.Prime)
    {d c : ℝ} (hd : d≤dens s) (hc : cost s≤c) (gap : 0<(e:ℝ)*d-1)
    (err : ((e:ℝ)*c)^2 < (N:ℝ)*((e:ℝ)*d-1)^2) : N < e*(sift s N).card := by
  have hNr : 0<(N:ℝ) := by exact_mod_cast hN
  have her : 0<(e:ℝ) := by exact_mod_cast he
  have hsr := Real.sqrt_pos.mpr hNr
  have hsq := Real.sq_sqrt hNr.le
  have hg : (e:ℝ)*c < Real.sqrt N*((e:ℝ)*d-1) := by
    have hy := mul_pos hsr gap
    have hsq' : (Real.sqrt N*((e:ℝ)*d-1))^2 = (N:ℝ)*((e:ℝ)*d-1)^2 := by rw [mul_pow,hsq]
    nlinarith
  have hx := (abs_le.mp (sift_error s hs (N:ℝ) hNr.le)).1
  rw [Nat.floor_natCast] at hx
  have H := mul_lt_mul_of_pos_left hg hsr
  have H' := mul_le_mul_of_nonneg_left hc hsr.le
  have H'' := mul_le_mul_of_nonneg_left hd hNr.le
  have hh := mul_le_mul_of_nonneg_left (show (N:ℝ)*d-Real.sqrt N*c ≤ ((sift s N).card:ℝ) by linarith) her.le
  exact_mod_cast (show (N:ℝ) < (e:ℝ)*(sift s N).card by
    have hex : Real.sqrt N*(Real.sqrt N*((e:ℝ)*d-1)) = (N:ℝ)*((e:ℝ)*d-1) := by rw [←mul_assoc,←sq,hsq]
    rw [hex] at H
    linarith)

theorem small_sift {N e : ℕ} (hN : 2^21≤N) (he : 2≤e) (he' : e<84) (hidx : 5*e≤6*bits N)
    {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (hc : s.card+2≤e) : N<e*(sift s N).card := by
  let t := Nat.primesBelow (cutoff e)
  obtain ⟨hu,ht,hd,hh⟩ := small_table ⟨e,he'⟩ he
  change e-2 ≤ t.card at ht
  change 0 < (e:ℚ)*ratD t-1 at hd
  change ((e:ℚ)*ratC t)^2 < (boundN e:ℚ)*((e:ℚ)*ratD t-1)^2 at hh
  have h := worst_primes s hs (cutoff e) hu (by omega : s.card ≤ t.card)
  have hr : ((ratD t : ℚ):ℝ) ≤ dens s := (cast_ratD t).le.trans h.1
  apply count_of_gap (by omega) (by omega) hs hr (h.2.trans (cost_le_ratC (fun q hq => (Nat.prime_of_mem_primesBelow hq).pos)))
  · exact_mod_cast hd
  · have ht' : ((e:ℝ)*(ratC t:ℝ))^2 < (boundN e:ℝ)*((e:ℝ)*(ratD t:ℝ)-1)^2 := by exact_mod_cast hh
    have hn : (boundN e:ℝ) ≤ N := by exact_mod_cast min_bound hN hidx
    exact ht'.trans_le (mul_le_mul_of_nonneg_right hn (sq_nonneg _))

end BookerResidues
end

section
open Finset
namespace BookerResidues

theorem telescoping (b : ℕ) : dens (Icc 2 (b+1)) = ((b:ℝ)+1)⁻¹ := by
  induction b with
  | zero => simp [dens]
  | succ b ih =>
    unfold dens at ih ⊢
    rw [prod_Icc_succ_top (by omega : 2 ≤ (b+1)+1), ih]
    push_cast
    have h1 : (b:ℝ)+1 ≠ 0 := by positivity
    have h2 : (b:ℝ)+1+1 ≠ 0 := by positivity
    field_simp
    ring

theorem coarse_dens (s : Finset ℕ) (hs : ∀ q∈s, q.Prime) (e : ℕ) (he : s.card+2≤e) :
    ((e:ℝ)-1)⁻¹ ≤ dens s := by
  have he2 : 2≤e := by omega
  let T := Icc 2 (e-1)
  have hcard : s.card ≤ T.card := by simp [T]; omega
  have htop : 1 ≤ e := by omega
  have hpos {a : ℕ} (ha : a ∈ s ∪ T) : 1≤a := by
    rcases mem_union.mp ha with h | h
    · exact (hs _ h).one_le
    · have := (mem_Icc.mp h).1; omega
  have mono {a b:ℕ} (ha : 0<a) (hb : a≤b) : (1:ℝ)-(a:ℝ)⁻¹ ≤ 1-(b:ℝ)⁻¹ :=
    sub_le_sub_left (inv_anti₀ (by exact_mod_cast ha) (by exact_mod_cast hb)) _
  have hu : (1:ℝ) ≤ e := by exact_mod_cast htop
  have h : dens T ≤ dens s := by
    apply product_low (c:=1-(e:ℝ)⁻¹) hcard (sub_nonneg.mpr (inv_le_one_of_one_le₀ hu)) (sub_le_self _ (by positivity))
    · intro a ha
      exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hpos ha))
    · intro a ha
      have ⟨ham,han⟩ := mem_sdiff.mp ha
      have h2 := (hs _ ham).two_le
      apply mono (by omega)
      by_contra! hsmall
      exact han (mem_Icc.mpr ⟨h2,by omega⟩)
    · intro a ha
      have ⟨h2,hlt⟩ := mem_Icc.mp (mem_sdiff.mp ha).1
      exact mono (by omega) (by omega)
  have hi : e-1 = e-2+1 := by omega
  have heq : ((e-2:ℕ):ℝ)+1=(e:ℝ)-1 := by rw [Nat.cast_sub he2]; push_cast; ring
  simpa [T,hi,telescoping,heq] using h

def adjustment (q : ℕ) : ℚ := (1+(Nat.sqrt q:ℚ)⁻¹)*(8/9)

theorem adjustment_bank : ∏ q ∈ Nat.primesBelow 64, adjustment q ≤ 16 := by decide +kernel

theorem coarse_cost (s : Finset ℕ) (hs : ∀ q∈s, q.Prime) :
    cost s ≤ 16*(9/8:ℝ)^s.card := by
  let P := Nat.primesBelow 64
  let T := s.filter (· ∈ P)
  have hsub : T ⊆ P := fun q hq => (mem_filter.mp hq).2
  have oneadj (q : ℕ) (hq : q ∈ P) : (1:ℝ) ≤ adjustment q := by
    have hp := (Nat.mem_primesBelow.mp hq).2
    have hsmall := (Nat.mem_primesBelow.mp hq).1
    have hl : 1≤q.sqrt := Nat.le_sqrt.mpr hp.one_le
    have hu : q.sqrt ≤ 8 := by have := Nat.sqrt_le q; nlinarith
    have hl' : (0:ℝ) < q.sqrt := by exact_mod_cast hl
    have hu' : (q.sqrt:ℝ) ≤ 8 := by exact_mod_cast hu
    push_cast [adjustment]
    field_simp
    linarith
  have hb : ∏ q ∈ T, (adjustment q : ℝ) ≤ 16 := by
    have h := Finset.prod_le_prod_of_subset_of_one_le hsub (fun q hq => (oneadj q (hsub hq)).trans' zero_le_one) (fun q hq _ => oneadj q hq)
    exact h.trans (by exact_mod_cast adjustment_bank)
  have heach (q : ℕ) (hq : q ∈ s) : 1+(Real.sqrt q)⁻¹ ≤
      (9/8:ℝ)*(if q ∈ P then (adjustment q:ℝ) else 1) := by
    by_cases h : q∈P
    · simp only [h,if_true,adjustment]; push_cast
      have hpos : (0:ℝ) < q.sqrt := by exact_mod_cast (Nat.le_sqrt.mpr (hs _ hq).one_le : 1≤q.sqrt)
      have hlt : (q.sqrt:ℝ) ≤ Real.sqrt q := by
        apply (Real.le_sqrt (by positivity) (by positivity)).mpr
        exact_mod_cast (by simpa [pow_two] using Nat.sqrt_le q : q.sqrt^2 ≤ q)
      have he := inv_anti₀ hpos hlt
      linarith
    · have h64 : 64≤q := le_of_not_gt fun hh => h (Nat.mem_primesBelow.mpr ⟨hh,hs _ hq⟩)
      have hsqrt : (8:ℝ) ≤ Real.sqrt q := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by norm_num; exact_mod_cast h64)
      have hh := inv_anti₀ (by norm_num : (0:ℝ)<8) hsqrt
      simp only [h,if_false,mul_one]; linarith
  have hx := Finset.prod_le_prod (fun q (_:q∈s) => (by positivity : (0:ℝ) ≤ 1+(Real.sqrt q)⁻¹)) heach
  rw [prod_mul_distrib,prod_const, ←prod_filter] at hx
  change cost s ≤ (9/8:ℝ)^s.card * ∏ q ∈ T, (adjustment q:ℝ) at hx
  exact hx.trans (by rw [mul_comm]; gcongr)

end BookerResidues
end

section
namespace BookerResidues

private noncomputable def envelope (e : ℕ) : ℝ := 256*(e:ℝ)^4*(9/8:ℝ)^(2*e)

private theorem envelope_mono : Monotone envelope := by
  intro a b h
  unfold envelope
  gcongr
  norm_num

private theorem envelope_step (a : ℕ) (ha : 12≤a) : envelope (a+12) ≤ 1024*envelope a := by
  have h : (a:ℝ)+12 ≤ 2*a := by exact_mod_cast (show a+12≤2*a by omega)
  have hratio : (16:ℝ)*(9/8:ℝ)^24 ≤ 1024 := by norm_num
  have hnon : 0≤envelope a := by unfold envelope; positivity
  calc envelope (a+12) = 256*((a:ℝ)+12)^4*((9/8:ℝ)^(2*a)*(9/8:ℝ)^24) := by
          simp only [envelope,Nat.cast_add,Nat.cast_ofNat,Nat.mul_add,pow_add]
      _ ≤ 256*(2*(a:ℝ))^4*((9/8:ℝ)^(2*a)*(9/8:ℝ)^24) := by gcongr
      _ = (16*(9/8:ℝ)^24)*envelope a := by unfold envelope; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hratio hnon

private theorem envelope_band (j : ℕ) :
    envelope (12*(j+7)+11) < (2:ℝ)^(10*(j+7)-1) := by
  induction j with
  | zero => norm_num [envelope]
  | succ j ih =>
    have h := envelope_step (12*(j+7)+11) (by omega)
    have he : 10*(j+1+7)-1 = 10*(j+7)-1+10 := by omega
    have he' : 12*(j+1+7)+11 = (12*(j+7)+11)+12 := by omega
    rw [he,he',pow_add]
    norm_num1
    linarith

theorem large_sift {N e : ℕ} (hN : 2^21≤N) (he : 84≤e) (hidx : 5*e≤6*bits N)
    {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (hc : s.card+2≤e) : N<e*(sift s N).card := by
  let j := e/12-7
  have hlow : 12*(j+7) ≤ e := by dsimp [j]; omega
  have htop : e ≤ 12*(j+7)+11 := by dsimp [j]; omega
  have hlog : 10*(j+7)-1 ≤ Nat.log 2 N := by unfold bits at hidx; omega
  have hpow : 2^(10*(j+7)-1) ≤ N :=
    (Nat.pow_le_pow_right (by decide) hlog).trans (Nat.pow_log_le_self _ (by omega))
  have hen : envelope e < (N:ℝ) := (envelope_mono htop).trans_lt ((envelope_band j).trans_le (by exact_mod_cast hpow))
  have hr := coarse_dens s hs e hc
  have hcost : cost s ≤ 16*(9/8:ℝ)^e :=
    (coarse_cost s hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num))
  have ep : (1:ℝ)<e := by exact_mod_cast (by omega : 1<e)
  have heq : (e:ℝ)*((e:ℝ)-1)⁻¹-1 = ((e:ℝ)-1)⁻¹ := by
    field_simp [ne_of_gt (sub_pos.mpr ep)]; ring
  apply count_of_gap (by omega) (by omega) hs hr hcost
  · rw [heq]; positivity
  · rw [heq,inv_pow,←div_eq_mul_inv]
    apply (lt_div_iff₀ (by positivity)).mpr
    have hh : ((e:ℝ)-1)^2 ≤ (e:ℝ)^2 := by nlinarith
    calc _ ≤ ((e:ℝ)*(16*(9/8:ℝ)^e))^2*(e:ℝ)^2 := by gcongr
         _ = envelope e := by unfold envelope; rw [Nat.mul_comm 2 e,pow_mul]; ring
         _ < _ := hen

theorem rough_valid (N : ℕ) (hN : 2^21≤N) : roughBound N (bits N) := by
  intro e he hi s hs hc
  by_cases h : e<84
  · exact small_sift hN he h hi hs hc
  · exact large_sift hN (by omega) hi hs hc

theorem large_all_residues (p : ℕ) [Fact p.Prime] (hp : 2^21≤p-1) :
    choices id (primeUnits p) = Finset.univ := all_residues p hp (rough_valid _ hp)

end BookerResidues
end

section
/-
MIT License

Copyright (c) 2026 Neal Patel

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- The three bitmask primitives come from the A366274 wheel sieve as carried in
   Dmitry Golubev's OMA #220861 prime-counting proof and the A357741 window.
   The residue masks below apply them to the affine progression k*n - 1. -/
namespace BookerResidues.Grid
/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1



def first (lo d r : ℕ) := (r + d - lo % d) % d

theorem first_char {lo d r i : ℕ} (hd : 0 < d) :
    (lo+i : ZMod d) = (r : ZMod d) ↔ first lo d r ≤ i ∧ d ∣ i-first lo d r := by
  have hit : ((first lo d r : ℕ) : ZMod d) = (r : ZMod d) - lo := by
    simp only [first, ZMod.natCast_mod, Nat.cast_sub (show lo % d ≤ r+d by have := Nat.mod_lt lo hd; omega)]
    simp
  have he : (lo+i : ZMod d) = (r : ZMod d) ↔ (i : ZMod d) = (first lo d r : ZMod d) := by
    rw [hit]
    constructor <;> intro h <;> linear_combination h
  have hfirst : first lo d r < d := Nat.mod_lt _ hd
  rw [he,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hfirst]
  constructor
  · intro h
    rw [←h]
    exact ⟨Nat.mod_le _ _, Nat.dvd_sub_mod i⟩
  · rintro ⟨hl,hdv⟩
    have : i = (i-first lo d r) + first lo d r := (Nat.sub_add_cancel hl).symm
    conv_lhs => rw [this, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdv, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt hfirst

def pulse (w d j : ℕ) : ℕ :=
  if w ≤ j then 0 else if w-j ≤ d then 1 <<< j else multMask d (tB w d) <<< j

theorem pulse_bit {w d j i : ℕ} (hi : i<w) (hd : 0<d) :
    (pulse w d j).testBit i = true ↔ j ≤ i ∧ d ∣ i-j := by
  unfold pulse
  split_ifs with hj hp
  · simp; omega
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro ⟨h,hz⟩; exact ⟨h,hz ▸ dvd_zero _⟩
    · rintro ⟨h,hh⟩; exact ⟨h,Nat.eq_zero_of_dvd_of_lt hh (by omega)⟩
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_multMask hd]
    have := lt_mul_two_pow_tB (S:=w) hd
    simp [show i-j < d*2^tB w d by omega]

def inverse (k d : ℕ) : ℕ :=
  ((Nat.gcdA k d) % (d : ℤ)).toNat

theorem inverse_mod {k d : ℕ} (hd : 0<d) (hh : k.Coprime d) :
    (k : ZMod d) * (inverse k d : ZMod d) = 1 := by
  have e := Nat.gcd_eq_gcd_ab k d
  have eg : ((k.gcd d : ℕ) : ZMod d) = (k : ZMod d) * (Nat.gcdA k d : ZMod d) := by
    have h := congrArg (fun z : ℤ => (z : ZMod d)) e
    simpa using h
  have invc : (inverse k d : ZMod d) = (Nat.gcdA k d : ZMod d) := by
    rw [inverse, ← Int.cast_natCast (R:=ZMod d), Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hd.ne')), ZMod.intCast_mod]
  rw [invc, ←eg, hh.gcd_eq_one, Nat.cast_one]

end BookerResidues.Grid
end

section
open Finset
namespace BookerResidues.Grid

def strike (k lo w d : ℕ) : ℕ :=
  if k.Coprime d then pulse w d (first lo d (inverse k d)) else 0

theorem strike_bit {k lo w d i : ℕ} (hk : 0<k) (hl : 0<lo) (hi : i<w) (hd : 0<d) :
    (strike k lo w d).testBit i = true ↔ d ∣ k*(lo+i)-1 := by
  have hpos : 1 ≤ k*(lo+i) := Nat.mul_pos hk (by omega)
  have he : d ∣ k*(lo+i)-1 ↔ (k : ZMod d) * (lo+i : ZMod d) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpos]
    push_cast; exact sub_eq_zero
  rw [he]
  unfold strike
  split_ifs with hc
  · rw [pulse_bit hi hd, ←first_char hd]
    have hinv := inverse_mod hd hc
    constructor
    · rintro hh; rw [hh]; exact hinv
    · intro hh
      linear_combination (inverse k d : ZMod d) * hh - ((lo+i : ZMod d)) * hinv
  · simp only [Nat.zero_testBit,Bool.false_eq_true, false_iff]
    intro hh
    have hdiv := he.mpr hh
    have h₁ : k.gcd d ∣ k*(lo+i)-1 := (Nat.gcd_dvd_right k d).trans hdiv
    have h₂ : k.gcd d ∣ k*(lo+i) := (Nat.gcd_dvd_left k d).trans (dvd_mul_right _ _)
    have h := Nat.dvd_sub h₂ h₁
    have hdiff : k*(lo+i) - (k*(lo+i)-1) = 1 := by omega
    exact hc (Nat.eq_one_of_dvd_one (hdiff ▸ h))

def join (ds : List ℕ) (f : ℕ → ℕ) : ℕ :=
  ds.foldl (fun z d => z ||| f d) 0

theorem join_bit (ds : List ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (join ds f).testBit i = true ↔ ∃ d ∈ ds, (f d).testBit i = true := by
  have aux (l : List ℕ) (z : ℕ) : (l.foldl (fun z d => z ||| f d) z).testBit i = true ↔
      z.testBit i = true ∨ ∃ d ∈ l, (f d).testBit i=true := by
    induction l generalizing z with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons,ih,Nat.testBit_lor,Bool.or_eq_true]
      simp only [List.mem_cons,exists_eq_or_imp]; tauto
  simpa [join] using aux ds 0

def smooth (lo w k : ℕ) := if k=1 then 2^w-1 else
  join (List.range' k (257-k)) (strike k lo w)
theorem smooth_sound {lo w k i : ℕ} (hk : 0<k) (hlo : 256<lo) (hi : i<w)
    (h : (smooth lo w k).testBit i = true) :
    ∀ q ∈ (k*(lo+i)-1).primeFactors, q < lo+i := by
  intro q hq
  have hq₁ := Nat.prime_of_mem_primeFactors hq
  have hq₂ := Nat.dvd_of_mem_primeFactors hq
  by_cases he : k=1
  · subst k
    simp only [one_mul] at *
    have := Nat.le_of_dvd (by omega : 0<lo+i-1) hq₂
    omega
  · rw [smooth, if_neg he, join_bit] at h
    obtain ⟨d, hd, hb⟩ := h
    rw [List.mem_range'] at hd
    obtain ⟨j,hj,hd⟩ := hd
    have hdu : d ≤ 256 := by omega
    have hkd : k ≤ d := by omega
    have hdp : 0<d := by omega
    have hdv := (strike_bit hk (by omega) hi hdp).mp hb
    obtain ⟨c, hc⟩ := hdv
    have hmul : d*c < d*(lo+i) := by
      have hh := Nat.mul_le_mul_right (lo+i) hkd
      have hpos := Nat.mul_pos hk (show 0<lo+i by omega)
      omega
    have hcsmall := (Nat.mul_lt_mul_left hdp).mp hmul
    rw [hc] at hq₂
    rcases hq₁.dvd_mul.mp hq₂ with hdq | hcq
    · have := Nat.le_of_dvd hdp hdq; omega
    · have hcpos : 0<c := by
        by_contra! hz
        have hm : c=0 := by omega
        have := Nat.mul_le_mul_right (lo+i) (show 1≤k by omega)
        simp [hm] at hc; omega
      have := Nat.le_of_dvd hcpos hcq
      omega

end BookerResidues.Grid
end

section
namespace BookerResidues.Grid
def Witness (p : ℕ) : Prop :=
  ∃ u : ℕ, Squarefree u ∧ (∀ r ∈ u.primeFactors, r<p) ∧ p ∣ u+1

theorem short_range : ∀ p : Fin 257, 11 ≤ p.val → p.val.Prime → Witness p.val := by
  have tab : ∀ p : Fin 257, 11 ≤ p.val → p.val.Prime → ∃ k : Fin 26,
      Squarefree (k.val*p.val-1) ∧ (∀ r ∈ (k.val*p.val-1).primeFactors, r < p.val) ∧
      p.val ∣ (k.val*p.val-1)+1 := by decide +kernel
  intro p hp hpr
  obtain ⟨k,hk⟩ := tab p hp hpr
  exact ⟨k.val*p.val-1,hk⟩

end BookerResidues.Grid
end

section
namespace BookerResidues.Grid
set_option maxRecDepth 10000 in
def bank : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393]
def trials : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem bank_exact : bank = (List.range' 2 7398).filter (fun p => trials.all fun d => p == d || p%d != 0) := by decide +kernel

theorem bank_complete {p : ℕ} (hp : p.Prime) (hl : p < 7400) : p ∈ bank := by
  rw [bank_exact,List.mem_filter]
  refine ⟨List.mem_range'.mpr ⟨p-2, by omega, by have := hp.two_le; omega⟩, List.all_eq_true.mpr ?_⟩
  intro d hd
  have hd2 : 2≤d := (by decide : ∀ x ∈ trials, 2 ≤ x) d hd
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
  by_cases h : p % d = 0
  · left
    exact ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega) |>.symm
  · exact Or.inr h

def sharedLayer (lo w k : ℕ) := clear (smooth lo w k)
  (join (bank.filter (fun p => decide (p*p ≤ k*(lo+w)))) (fun p => strike k lo w (p*p)))

theorem sharedLayer_sound {lo w k i : ℕ} (hk : 0<k) (hl : 256<lo) (hi : i<w)
    (htop : k*(lo+w)<7400^2) (h : (sharedLayer lo w k).testBit i = true) : Witness (lo+i) := by
  rw [sharedLayer, testBit_clear, Bool.and_eq_true, Bool.not_eq_true'] at h
  have hpos : 1<k*(lo+i) := by
    have := Nat.mul_le_mul_right (lo+i) (show 1≤k by omega)
    simp only [one_mul] at this; omega
  refine ⟨k*(lo+i)-1, ?_, smooth_sound hk hl hi h.1, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    have hle := Nat.le_of_dvd (by omega : 0<k*(lo+i)-1) hd
    have hh := Nat.mul_le_mul_left k (show lo+i ≤ lo+w by omega)
    have hb : p*p ≤ k*(lo+w) := by omega
    have hsmall : p<7400 := by
      by_contra! hbig
      have hmul := Nat.mul_self_le_mul_self hbig
      omega
    have hm : p ∈ bank.filter (fun p => decide (p*p ≤ k*(lo+w))) := by
      simp [bank_complete hp hsmall,hb]
    have hs := (strike_bit hk (by omega) hi (Nat.mul_pos hp.pos hp.pos)).mpr hd
    have hmem := (join_bit _ (fun p => strike k lo w (p*p)) i).mpr ⟨p,hm,hs⟩
    rw [h.2] at hmem; contradiction
  · rw [Nat.sub_add_cancel (by omega)]; exact dvd_mul_left _ _

def sharedVerified (lo w K : ℕ) : Bool :=
  (join (List.range' 1 K) (sharedLayer lo w)) % 2^w == 2^w-1

theorem sharedVerified_sound {lo w K : ℕ} (hl : 256<lo) (htop : K*(lo+w)<7400^2)
    (hv : sharedVerified lo w K = true) (p : ℕ) (hp : lo≤p) (hb : p<lo+w) : Witness p := by
  let i := p-lo
  have hi : i<w := by dsimp [i]; omega
  have he : p=lo+i := by dsimp [i]; omega
  have hh := congrArg (fun v : ℕ => v.testBit i) (beq_iff_eq.mp hv)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and] at hh
  obtain ⟨k,hk,hm⟩ := (join_bit (List.range' 1 K) (sharedLayer lo w) i).mp hh
  obtain ⟨j,hj,hh⟩ := List.mem_range'.mp hk
  have ht := Nat.mul_le_mul_right (lo+w) (show k≤K by omega)
  exact he ▸ sharedLayer_sound (by omega) hl hi (by omega) hm
end BookerResidues.Grid
end

section
namespace BookerResidues.Grid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block63 : sharedVerified (257+32768*63) 32768 18 = true := by decide +kernel
end BookerResidues.Grid
end

section
namespace BookerResidues.Grid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block0 : sharedVerified (257+32768*0) 32768 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block1 : sharedVerified (257+32768*1) 32768 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block2 : sharedVerified (257+32768*2) 32768 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block3 : sharedVerified (257+32768*3) 32768 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block4 : sharedVerified (257+32768*4) 32768 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block5 : sharedVerified (257+32768*5) 32768 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block6 : sharedVerified (257+32768*6) 32768 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block7 : sharedVerified (257+32768*7) 32768 17 = true := by decide +kernel
end BookerResidues.Grid
end

section
namespace BookerResidues.Grid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block8 : sharedVerified (257+32768*8) 32768 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block9 : sharedVerified (257+32768*9) 32768 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block10 : sharedVerified (257+32768*10) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block11 : sharedVerified (257+32768*11) 32768 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block12 : sharedVerified (257+32768*12) 32768 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block13 : sharedVerified (257+32768*13) 32768 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block14 : sharedVerified (257+32768*14) 32768 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block15 : sharedVerified (257+32768*15) 32768 18 = true := by decide +kernel
end BookerResidues.Grid
end

section
namespace BookerResidues.Grid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block16 : sharedVerified (257+32768*16) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block17 : sharedVerified (257+32768*17) 32768 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block18 : sharedVerified (257+32768*18) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block19 : sharedVerified (257+32768*19) 32768 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block20 : sharedVerified (257+32768*20) 32768 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block21 : sharedVerified (257+32768*21) 32768 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block22 : sharedVerified (257+32768*22) 32768 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block23 : sharedVerified (257+32768*23) 32768 18 = true := by decide +kernel
end BookerResidues.Grid
end

section
namespace BookerResidues.Grid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block24 : sharedVerified (257+32768*24) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block25 : sharedVerified (257+32768*25) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block26 : sharedVerified (257+32768*26) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block27 : sharedVerified (257+32768*27) 32768 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block28 : sharedVerified (257+32768*28) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block29 : sharedVerified (257+32768*29) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block30 : sharedVerified (257+32768*30) 32768 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block31 : sharedVerified (257+32768*31) 32768 15 = true := by decide +kernel
end BookerResidues.Grid
end

section
namespace BookerResidues.Grid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block32 : sharedVerified (257+32768*32) 32768 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block33 : sharedVerified (257+32768*33) 32768 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block34 : sharedVerified (257+32768*34) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block35 : sharedVerified (257+32768*35) 32768 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block36 : sharedVerified (257+32768*36) 32768 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block37 : sharedVerified (257+32768*37) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block38 : sharedVerified (257+32768*38) 32768 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block39 : sharedVerified (257+32768*39) 32768 18 = true := by decide +kernel
end BookerResidues.Grid
end

section
namespace BookerResidues.Grid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block40 : sharedVerified (257+32768*40) 32768 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block41 : sharedVerified (257+32768*41) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block42 : sharedVerified (257+32768*42) 32768 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block43 : sharedVerified (257+32768*43) 32768 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block44 : sharedVerified (257+32768*44) 32768 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block45 : sharedVerified (257+32768*45) 32768 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block46 : sharedVerified (257+32768*46) 32768 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block47 : sharedVerified (257+32768*47) 32768 18 = true := by decide +kernel
end BookerResidues.Grid
end

section
namespace BookerResidues.Grid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block48 : sharedVerified (257+32768*48) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block49 : sharedVerified (257+32768*49) 32768 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block50 : sharedVerified (257+32768*50) 32768 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block51 : sharedVerified (257+32768*51) 32768 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block52 : sharedVerified (257+32768*52) 32768 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block53 : sharedVerified (257+32768*53) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block54 : sharedVerified (257+32768*54) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block55 : sharedVerified (257+32768*55) 32768 21 = true := by decide +kernel
end BookerResidues.Grid
end

section
namespace BookerResidues.Grid
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block56 : sharedVerified (257+32768*56) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block57 : sharedVerified (257+32768*57) 32768 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block58 : sharedVerified (257+32768*58) 32768 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block59 : sharedVerified (257+32768*59) 32768 15 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block60 : sharedVerified (257+32768*60) 32768 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block61 : sharedVerified (257+32768*61) 32768 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem block62 : sharedVerified (257+32768*62) 32768 16 = true := by decide +kernel
end BookerResidues.Grid
end

section
namespace BookerResidues.Grid
def multiplier (b : Fin 64) : ℕ :=
  ([22,15,19,14,14,18,20,17,15,21,16,25,15,18,15,18,16,23,16,14,20,15,17,18,16,16,16,18,16,16,19,15,15,14,16,15,18,16,18,18,18,16,20,15,14,17,18,18,16,14,18,19,18,16,16,21,16,15,16,15,14,23,16,18] : List ℕ)[b.val]?.getD 0

theorem covered_range (h : ∀ b : Fin 64, sharedVerified (257+32768*b.val) 32768 (multiplier b) = true)
    {p : ℕ} (hp : 257≤p) (hb : p≤2^21) : Witness p := by
  let b : Fin 64 := ⟨(p-257)/32768, by omega⟩
  have hmax : multiplier b ≤ 25 := (by decide : ∀ a : Fin 64, multiplier a ≤ 25) b
  have hbase : b.val < 64 := b.isLt
  have hm := Nat.mul_le_mul_right (257+32768*b.val+32768) hmax
  apply sharedVerified_sound (lo:=257+32768*b.val) (by omega) (by omega) (h b) p
  · dsimp [b]; omega
  · dsimp [b]; omega

theorem original_of_blocks (h : ∀ b : Fin 64, sharedVerified (257+32768*b.val) 32768 (multiplier b) = true) :
    OMA.R_oeis_a359504_R2.H1 := by
  intro p h11 hPrime
  let : Fact p.Prime := ⟨hPrime⟩
  by_cases hlarge : 2^21 ≤ p-1
  · exact witness_of_cover p (large_all_residues p hlarge)
  by_cases hs : p<257
  · exact short_range ⟨p,hs⟩ h11 hPrime
  exact covered_range h (by omega) (by omega)

end BookerResidues.Grid
end

section
theorem OMA.solution : OMA.R_oeis_a359504_R2.H1 := by
  apply BookerResidues.Grid.original_of_blocks
  intro b
  fin_cases b
  · exact BookerResidues.Grid.block0
  · exact BookerResidues.Grid.block1
  · exact BookerResidues.Grid.block2
  · exact BookerResidues.Grid.block3
  · exact BookerResidues.Grid.block4
  · exact BookerResidues.Grid.block5
  · exact BookerResidues.Grid.block6
  · exact BookerResidues.Grid.block7
  · exact BookerResidues.Grid.block8
  · exact BookerResidues.Grid.block9
  · exact BookerResidues.Grid.block10
  · exact BookerResidues.Grid.block11
  · exact BookerResidues.Grid.block12
  · exact BookerResidues.Grid.block13
  · exact BookerResidues.Grid.block14
  · exact BookerResidues.Grid.block15
  · exact BookerResidues.Grid.block16
  · exact BookerResidues.Grid.block17
  · exact BookerResidues.Grid.block18
  · exact BookerResidues.Grid.block19
  · exact BookerResidues.Grid.block20
  · exact BookerResidues.Grid.block21
  · exact BookerResidues.Grid.block22
  · exact BookerResidues.Grid.block23
  · exact BookerResidues.Grid.block24
  · exact BookerResidues.Grid.block25
  · exact BookerResidues.Grid.block26
  · exact BookerResidues.Grid.block27
  · exact BookerResidues.Grid.block28
  · exact BookerResidues.Grid.block29
  · exact BookerResidues.Grid.block30
  · exact BookerResidues.Grid.block31
  · exact BookerResidues.Grid.block32
  · exact BookerResidues.Grid.block33
  · exact BookerResidues.Grid.block34
  · exact BookerResidues.Grid.block35
  · exact BookerResidues.Grid.block36
  · exact BookerResidues.Grid.block37
  · exact BookerResidues.Grid.block38
  · exact BookerResidues.Grid.block39
  · exact BookerResidues.Grid.block40
  · exact BookerResidues.Grid.block41
  · exact BookerResidues.Grid.block42
  · exact BookerResidues.Grid.block43
  · exact BookerResidues.Grid.block44
  · exact BookerResidues.Grid.block45
  · exact BookerResidues.Grid.block46
  · exact BookerResidues.Grid.block47
  · exact BookerResidues.Grid.block48
  · exact BookerResidues.Grid.block49
  · exact BookerResidues.Grid.block50
  · exact BookerResidues.Grid.block51
  · exact BookerResidues.Grid.block52
  · exact BookerResidues.Grid.block53
  · exact BookerResidues.Grid.block54
  · exact BookerResidues.Grid.block55
  · exact BookerResidues.Grid.block56
  · exact BookerResidues.Grid.block57
  · exact BookerResidues.Grid.block58
  · exact BookerResidues.Grid.block59
  · exact BookerResidues.Grid.block60
  · exact BookerResidues.Grid.block61
  · exact BookerResidues.Grid.block62
  · exact BookerResidues.Grid.block63
end
