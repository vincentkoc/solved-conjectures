import Green33TranslateOverlap

/-! Pair losses when a prescribed subset generates the forbidden sumset. -/
open Finset Green33TranslateOverlap
open scoped Pointwise
namespace Green33CoverCounting
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private def pairValue : Sym2 G → G := Sym2.lift ⟨(· + ·), add_comm⟩

private theorem sum_image (S : Finset G) : S.sym2.image pairValue = S+S := by
  ext z
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,mem,rfl⟩ := mem_image.mp h
    exact add_mem_add (mk_mem_sym2_iff.mp mem).1 (mk_mem_sym2_iff.mp mem).2
  · intro h
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp h
    exact mem_image.mpr ⟨Sym2.mk a b,mk_mem_sym2_iff.mpr ⟨ha,hb⟩,rfl⟩

omit [AddCommGroup G] [DecidableEq G] in
private theorem sym_inc {S A : Finset G} (h : S⊆A) : S.sym2⊆A.sym2 := by
  rintro ⟨a,b⟩ mem
  exact mk_mem_sym2_iff.mpr ((mk_mem_sym2_iff.mp mem).imp (fun ha => h ha) (fun _h => h _h))

theorem subsum_loss {S A : Finset G} (inc : S⊆A) :
    (S.card+1).choose 2 ≤ (S+S).card + sumExcess A := by
  classical
  have sub := sym_inc inc
  have cover : A+A ⊆ (S+S) ∪ (A.sym2\S.sym2).image pairValue := by
    rw [←sum_image A,←sum_image S]
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    by_cases hs : p∈S.sym2
    · exact mem_union_left _ (mem_image_of_mem _ hs)
    · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hp,hs⟩))
  have u := (card_le_card cover).trans (card_union_le ..)
  have img := card_image_le (s:=A.sym2\S.sym2) (f:=pairValue)
  have h := card_sdiff_add_card_eq_card sub
  simp only [card_sym2] at h
  unfold sumExcess
  omega

/-- An ordered pair whose first element is outside the seed and whose sum
lies in the seed sumset uses one surplus unordered pair, with at most two orders. -/
theorem contaminated_cross_pairs {S A : Finset G} (inc : S⊆A) :
    (((A\S)×ˢA).filter (fun p => p.1+p.2 ∈ S+S)).card ≤ 2*sumExcess A := by
  classical
  let U := (A.sym2\S.sym2).filter (fun p => pairValue p∈S+S)
  have uA : U ⊆ A.sym2 := fun p hp => (mem_sdiff.mp (mem_filter.mp hp).1).1
  have cover : A+A ⊆ (A.sym2\U).image pairValue := by
    rw [←sum_image A]
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    by_cases hit : p∈U
    · have s := (mem_filter.mp hit).2
      obtain ⟨q,hq,eq⟩ := mem_image.mp (show pairValue p ∈ S.sym2.image pairValue by rwa [sum_image])
      exact mem_image.mpr ⟨q,mem_sdiff.mpr ⟨sym_inc inc hq,fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hq⟩,eq⟩
    · exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hp,hit⟩,rfl⟩
  have u := (card_le_card cover).trans card_image_le
  have h := card_sdiff_add_card_eq_card uA
  rw [card_sym2] at h
  have ub : U.card ≤ sumExcess A := by unfold sumExcess; omega
  let f (p : G×G) := Sym2.mk p.1 p.2
  apply le_trans _ (Nat.mul_le_mul_left 2 ub)
  apply card_le_mul_card_image_of_maps_to (f:=f) _ 2 _
  · rintro ⟨a,b⟩ hp
    obtain ⟨hab,sum⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨ha,out⟩ := mem_sdiff.mp ha
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mk_mem_sym2_iff.mpr ⟨ha,hb⟩,fun hs => out (mk_mem_sym2_iff.mp hs).1⟩,sum⟩
  · rintro ⟨x,y⟩ _
    apply (card_le_card (t:={(x,y),(y,x)}) ?_).trans card_le_two
    rintro ⟨a,b⟩ hp
    rcases Sym2.eq_iff.mp (mem_filter.mp hp).2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp

#print axioms subsum_loss
#print axioms contaminated_cross_pairs
end Green33CoverCounting
