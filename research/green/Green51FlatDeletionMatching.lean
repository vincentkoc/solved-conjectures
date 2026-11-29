import Green51PairSupport
import Green51LocalFlats

/-! # Endpoint pairs of a represented affine flat -/

open Finset Green51TenDimensions
open scoped Classical Pointwise
namespace Green51FlatDeletions
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

/-- Each point of the flat has a unique representing pair. Different pairs use disjoint labels. -/
theorem matching {A : Finset G} (noLinear : ¬FlatAt A 0) (W : Submodule F G) (t : G)
    (inside : t +ᵥ (W : Set G) ⊆ ↑(A+A)) (high : 3≤Module.finrank F W) :
    ∃e : W×Bool ↪ G, (∀i, e i ∈ A) ∧ (∀w : W,e (w,false)+e (w,true)=t+w.val) ∧
      ∀C⊆A, ∀w : W,t+w.val∈C+C ↔ e (w,false)∈C ∧ e (w,true)∈C := by
  classical
  have rep (w : W) : ∃a∈A,∃b∈A,a+b=t+w.val := mem_add.mp (inside ⟨w.val,w.property,rfl⟩)
  choose a ha b hb eq using rep
  let f : W×Bool → G := fun (w,i) => if i then b w else a w
  let P := univ.image f
  have inP (i : W×Bool) : f i∈P := mem_image_of_mem _ (mem_univ _)
  have sub : P⊆A := by
    rintro y hy
    obtain ⟨⟨w,i⟩,_,rfl⟩ := mem_image.mp hy
    cases i <;> simp [f,ha,hb]
  have covers : t +ᵥ (W : Set G) ⊆ ↑(P+P) := by
    rintro z ⟨w,hw,rfl⟩
    let v : W := ⟨w,hw⟩
    change t+v.val∈P+P
    rw [←eq v]
    exact add_mem_add (inP (v,false)) (inP (v,true))
  have free : ¬FlatAt P 0 := fun ⟨V,d,h⟩ => noLinear ⟨V,d,fun _ hz => add_subset_add sub sub (h hz)⟩
  have budget := Green51AffineMatchings.affine_flat_cost P (fun h => free ((flat_zero _).mpr h)) W t covers high
  have total : Fintype.card (W×Bool) = 2^(Module.finrank F W+1) := by
    rw [Fintype.card_prod, Module.card_eq_pow_finrank (K:=F),ZMod.card,Fintype.card_bool,pow_succ]
  have inj : Function.Injective f := by
    rw [←Set.injOn_univ,←coe_univ,←card_image_iff]
    exact le_antisymm card_image_le (by rw [card_univ,total];exact budget)
  let e : W×Bool ↪ G := ⟨f,inj⟩
  refine ⟨e,fun i => sub (inP i),eq,?_⟩
  have large := Green51AffineMatchings.five_labels A W t inside high
  intro C ca w
  have ne : e (w,false) ≠ e (w,true) := fun h => Bool.false_ne_true (congrArg Prod.snd (e.injective h))
  constructor
  · intro h
    obtain ⟨c,hc,d,hd,sum⟩ := mem_add.mp h
    have cd : c ≠ d := by
      rintro rfl
      have zero := (eq w).trans (sum.symm.trans (ZModModule.add_self c))
      exact ne (add_right_cancel (zero.trans (ZModModule.add_self (b w)).symm))
    have pairs := Green51PairSupport.pair_eq large noLinear (sub (inP (w,false))) (sub (inP (w,true)))
      (ca hc) (ca hd) ne cd ((eq w).trans sum.symm)
    have ss : ({e (w,false), e (w,true)} : Finset G) ⊆ C := pairs ▸ insert_subset hc (singleton_subset_iff.mpr hd)
    exact ⟨ss (mem_insert_self ..),ss (mem_insert_of_mem (mem_singleton_self _))⟩
  · rintro ⟨h,j⟩
    exact (eq w) ▸ add_mem_add h j

end Green51FlatDeletions
#print axioms Green51FlatDeletions.matching
