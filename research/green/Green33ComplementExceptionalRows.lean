import Green33ComplementTranslationLoss
import Green33RestrictedArithmeticProjections

/-! A double in the self-sum row selects an edge of C × C. The set of
restricted sums of these edges supplies the arithmetic projection. -/

namespace Green33Projection

open Finset
open scoped Pointwise Classical

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def exceptional (B C : Finset G) (s : G) :=
  (C ×ˢ C).filter fun p => ∃ a ∈ B, a+a = s+p.1-p.2

def projection (B C : Finset G) (s : G) :=
  (exceptional B C s).image fun p => p.1+p.2

omit [Fintype G] in
theorem projection_bound (B C : Finset G) (s : G) :
    (projection B C s).card^6 ≤ C.card^8 * B.card^3 := by
  let D := B.image fun a => a+a-s
  have supply : ∀ z ∈ projection B C s, ∃ x ∈ C, ∃ y ∈ -C,
      x-y=z ∧ x+y∈D := by
    intro z hz
    obtain ⟨⟨x,v⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨hC,a,ha,eq⟩ := mem_filter.mp h
    obtain ⟨hx,hv⟩ := mem_product.mp hC
    refine ⟨x,hx,-v,by simpa using hv,by simp,mem_image.mpr ⟨a,ha,?_⟩⟩
    rw [eq]
    abel
  have cap := restricted_differences (projection B C s) supply
  have small : D.card ≤ B.card := card_image_le
  rw [card_neg] at cap
  calc
    _ ≤ _ := cap
    _ ≤ C.card^4 * C.card^4 * B.card^3 := by gcongr
    _ = _ := by ring

omit [AddCommGroup G] in
private theorem thin_preimage (P : Finset G) (f : G → G) (k : ℕ)
    (small : ∀ z, (univ.filter (fun y => f y = z)).card ≤ k) :
    (univ.filter (fun y => f y ∈ P)).card ≤ P.card*k := by
  rw [← sum_card_fiberwise_eq_card_filter univ P f]
  simpa using sum_le_sum (s := P) (fun z _ => small z)

theorem exceptional_cost (B C : Finset G) (s : G) (full : B+C=univ)
    (k : ℕ) (fiber : ∀ z, (univ.filter (fun y : G => y+y=z)).card ≤ k) :
    (exceptional B C s).card + Fintype.card G ≤
      k*(projection B C s).card + B.card*C.card := by
  let D := projection B C s
  let Y := univ.filter fun y : G => y+y-s ∈ D
  let Q := (B ×ˢ C).filter fun p => p.1+p.2 ∈ Y
  have choose_a (p : exceptional B C s) :
      ∃ a ∈ B, a+a = s+p.val.1-p.val.2 := (mem_filter.mp p.property).2
  choose a ha hdouble using choose_a
  have make (p : exceptional B C s) : (a p, p.val.2) ∈ Q := by
    obtain ⟨_,hv⟩ := mem_product.mp (mem_filter.mp p.property).1
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨ha p,hv⟩, mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have eq : (a p+p.val.2)+(a p+p.val.2)-s = p.val.1+p.val.2 := by
      calc
        _ = (a p+a p)+p.val.2+p.val.2-s := by abel
        _ = _ := by rw [hdouble]; abel
    rw [eq]
    exact mem_image_of_mem _ p.property
  let pack (p : exceptional B C s) : Q := ⟨(a p,p.val.2),make p⟩
  have inj : Function.Injective pack := by
    intro p q he
    have hab := congrArg (fun t : Q => t.val.1) he
    have hv := congrArg (fun t : Q => t.val.2) he
    change a p = a q at hab
    change p.val.2 = q.val.2 at hv
    have eq := (hdouble p).symm.trans ((congrArg (fun x : G => x+x) hab).trans (hdouble q))
    rw [hv] at eq
    exact Subtype.ext (Prod.ext (add_left_cancel (sub_left_inj.mp eq)) hv)
  have enc := card_le_card_of_injective inj
  have small : Y.card ≤ D.card*k := by
    apply thin_preimage
    intro z
    have pred : (fun y : G => y+y-s=z) = (fun y : G => y+y=z+s) :=
      funext fun y => propext sub_eq_iff_eq_add
    simpa only [pred] using fiber (z+s)
  have rangeSub : Q.image (fun p => p.1+p.2) ⊆ Y := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hp).2
  have raw := mixed_restriction B C full (show Q ⊆ B ×ˢ C from filter_subset ..)
  have img := card_le_card rangeSub
  change _ ≤ k*D.card+_
  rw [mul_comm k]
  omega

#print axioms projection_bound
#print axioms exceptional_cost

end Green33Projection
