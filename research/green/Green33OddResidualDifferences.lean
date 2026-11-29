import Green33AsymmetricFibers

/-! The difference-set form of the classical three-halves small-doubling argument. -/
namespace Green33OddResidual
open Finset Green33AsymmetricGap Green33TailEnergy
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Two translates of −B inside B−B witness many representations of any
difference in B−B when that difference set is small. -/
theorem popular_difference (B : Finset G) (t : G) (hit : t∈B-B) :
    2*B.card≤(B-B).card+diffReps B t := by
  obtain ⟨a,ha,b,hb,e⟩ := mem_sub.mp hit
  let X (v:G) := B.image (v-·)
  have size v : (X v).card=B.card := card_image_of_injective _ sub_right_injective
  have sub v (hv:v∈B) : X v⊆B-B := by
    rintro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact sub_mem_sub hv hx
  have cap : ((X a)∩(X b)).card≤diffReps B t := by
    apply card_le_card_of_injOn (fun z=>(a-z,b-z))
    · intro z hz
      obtain ⟨pa,pb⟩ := mem_inter.mp hz
      obtain ⟨x,hx,ex⟩ := mem_image.mp pa
      obtain ⟨y,hy,ey⟩ := mem_image.mp pb
      apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨by simpa [←ex] using hx,by simpa [←ey] using hy⟩,?_⟩
      change a-z-(b-z)=t
      rw [←e];abel
    · intro z _ w _ h
      exact sub_right_injective (congrArg Prod.fst h)
  have small := card_le_card (union_subset (sub a ha) (sub b hb))
  have count := card_union_add_card_inter (X a) (X b)
  rw [size,size] at count
  omega

/-- If |B−B| < 3|B|/2, then B−B is itself closed under subtraction. -/
theorem difference_closed (B : Finset G) (small : 2*(B-B).card<3*B.card)
    {t s:G} (ht:t∈B-B) (hs:s∈B-B) : t-s∈B-B := by
  let X (v:G) := B.filter fun x=> x-v∈B
  have sz v : (X v).card=diffReps B v := finish_card B v
  have big := card_union_add_card_inter (X s) (X t)
  rw [sz,sz] at big
  have sub : X s∪X t⊆B := union_subset (filter_subset ..) (filter_subset ..)
  have cnt := card_le_card sub
  have pos : 0<((X s)∩(X t)).card := by
    have a := popular_difference B t ht
    have b := popular_difference B s hs
    omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨p,q⟩ := mem_inter.mp hz
  have h := sub_mem_sub (mem_filter.mp p).2 (mem_filter.mp q).2
  rwa [show z-s-(z-t)=t-s by abel] at h

/-- The subgroup with carrier B−B, under the difference-set form of the three-halves bound. -/
def differenceGroup (B : Finset G) (ne:B.Nonempty) (small : 2*(B-B).card<3*B.card) :
    AddSubgroup G := by
  have zero : (0:G)∈B-B := by
    obtain ⟨x,hx⟩ := ne
    simpa using sub_mem_sub hx hx
  refine AddSubgroup.ofSub (B-B : Finset G) ⟨0,zero⟩ ?_
  intro x hx y hy
  change x+ -y∈B-B
  rw [←sub_eq_add_neg]
  exact difference_closed B small hx hy

#print axioms popular_difference
#print axioms difference_closed
end Green33OddResidual
