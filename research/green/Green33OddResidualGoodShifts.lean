import Green33OddResidualDifferences

/-! Popular translates of the residual set and its small difference set. -/
namespace Green33OddResidual
open Finset Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def misses (U Y : Finset G) (b:G) := (U.filter fun x=>b+x∉Y).card
def good (U Y : Finset G) := U.filter fun b=>16*misses U Y b≤U.card

/-- If at most one in 256 ordered pairs misses Y, all but a sixteenth of U
have a translate sending all but a sixteenth of U into Y. -/
theorem good_size (U Y : Finset G) (ne:U.Nonempty)
    (few : 256*(∑ b∈U,misses U Y b)≤U.card^2) : 15*U.card≤16*(good U Y).card := by
  let B := good U Y
  let E := U\B
  have pay (b:G) (hb:b∈E) : U.card≤16*misses U Y b := by
    obtain ⟨hit,nb⟩ := mem_sdiff.mp hb
    by_contra! h
    exact nb (mem_filter.mpr ⟨hit,h.le⟩)
  have z := sum_le_sum pay
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,←mul_sum] at z
  have part : (∑ b∈E,misses U Y b)≤∑ b∈U,misses U Y b := sum_le_sum_of_subset sdiff_subset
  have up := card_pos.mpr ne
  have bad : 16*E.card≤U.card := by
    apply Nat.le_of_mul_le_mul_right _ up
    nlinarith only [z,part,few]
  have count : E.card+B.card=U.card := card_sdiff_add_card_eq_card (show B⊆U from filter_subset ..)
  change 15*U.card≤16*B.card
  omega

def shift (U : Finset G) (b:G) := U.image (b+·)
theorem mem_shift {U:Finset G} {b z:G} : z∈shift U b ↔ z-b∈U := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    simpa using hv
  · intro h
    exact mem_image.mpr ⟨z-b,h,by abel⟩

theorem translate_count (U Y : Finset G) (b:G) :
    ((shift U b)∩Y).card+misses U Y b=U.card := by
  have eq : ((shift U b)∩Y)=(U.filter fun x=>b+x∈Y).image (b+·) := by
    ext z
    constructor
    · rintro hz
      obtain ⟨su,yy⟩ := mem_inter.mp hz
      obtain ⟨x,hx,ex⟩ := mem_image.mp su
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,by rwa [ex]⟩,ex⟩
    · rintro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨su,yy⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨mem_image_of_mem _ su,yy⟩
  rw [eq,card_image_of_injective _ (add_right_injective b)]
  exact U.card_filter_add_card_filter_not _

theorem hit_overlap (U Y : Finset G) (a b:G) :
    ((shift U a)∩Y).card+((shift U b)∩Y).card≤Y.card+diffReps U (a-b) := by
  let P (v:G) := shift U v∩Y
  have cap : ((P a)∩(P b)).card≤diffReps U (a-b) := by
    apply card_le_card_of_injOn (fun z=>(z-b,z-a))
    · intro z hz
      obtain ⟨l,r⟩ := mem_inter.mp hz
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_shift.mp (mem_inter.mp r).1,mem_shift.mp (mem_inter.mp l).1⟩,by dsimp;abel⟩
    · intro z _ w _ h
      exact sub_left_injective (congrArg Prod.fst h)
  have sub : P a∪P b⊆Y := union_subset inter_subset_right inter_subset_right
  have z := card_le_card sub
  have total := card_union_add_card_inter (P a) (P b)
  change (P a).card+(P b).card≤Y.card+diffReps U (a-b)
  omega

theorem good_difference_size [Fintype G] (U Y : Finset G) (ne : U.Nonempty)
    (tight : 16*Y.card≤17*U.card) : 13*(good U Y-good U Y).card≤16*U.card := by
  let B := good U Y
  let H := B-B
  have rich (t:G) (ht:t∈H) : 13*U.card≤16*diffReps U t := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp ht
    have u := (mem_filter.mp ha).2
    have v := (mem_filter.mp hb).2
    have p := translate_count U Y a
    have q := translate_count U Y b
    have w := hit_overlap U Y a b
    omega
  have z := sum_le_sum rich
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,←mul_sum] at z
  have total : (∑ t:G,diffReps U t)=U.card^2 := by
    simpa [diffReps,pow_two] using sum_card_fiberwise_eq_card_filter (U ×ˢ U) (univ:Finset G) (fun p:G×G => p.1-p.2)
  have bound := (sum_le_univ_sum_of_nonneg (s:=H) (f:=diffReps U) (fun _ => Nat.zero_le _)).trans total.le
  change 13*H.card≤16*U.card
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr ne)
  nlinarith only [z,bound]

#print axioms good_size
#print axioms mem_shift
#print axioms translate_count
#print axioms hit_overlap
#print axioms good_difference_size
end Green33OddResidual
