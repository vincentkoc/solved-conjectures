import Green33CyclicSupportLifts
import Green33TilingPrimeColors

/-! Translating occupied fibers into a common kernel turns a uniquely
represented quotient row into a sum of two prescribed sets. -/
namespace Green33CyclicTileParity
open Finset Green33ForcedLift
open scoped Classical Pointwise
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
variable {P : ℕ} [NeZero P] (π : G →+ H) (e : ZMod P ≃+ π.ker)

def fiberPoint (a : G) (v : ZMod P) : G := a+(e v).val

omit [DecidableEq G] [DecidableEq H] [NeZero P] in
private theorem point_inj (a : G) : Function.Injective (fiberPoint π e a) := by
  intro x y eq
  exact e.injective (Subtype.ext (add_left_cancel eq))

def slice (A : Finset G) (a : G) : Finset (ZMod P) :=
  univ.filter (fun x => fiberPoint π e a x ∈ A)

omit [DecidableEq G] [DecidableEq H] [NeZero P] in
private theorem above (a : G) (v : ZMod P) : π (fiberPoint π e a v)=π a := by
  simp only [fiberPoint,map_add,show π (e v).val=0 from (e v).property,add_zero]

omit [DecidableEq G] [DecidableEq H] [NeZero P] in
private theorem exists_point (a b : G) (eq : π b=π a) : ∃ v, fiberPoint π e a v=b := by
  let k : π.ker := ⟨b-a,by change π (b-a)=0;rw [map_sub,eq,sub_self]⟩
  refine ⟨e.symm k,?_⟩
  rw [fiberPoint,e.apply_symm_apply]
  change a+(b-a)=b
  abel

theorem slice_card (A : Finset G) (a : G) : (slice π e A a).card=(part π A (π a)).card := by
  let f : ZMod P ↪ G := ⟨_,point_inj π e a⟩
  have eq : (slice π e A a).map f=part π A (π a) := by
    ext b
    constructor
    · intro xb
      obtain ⟨x,hx,rfl⟩ := mem_map.mp xb
      exact mem_filter.mpr ⟨(mem_filter.mp hx).2,above π e a x⟩
    · intro hb
      obtain ⟨inA,eq⟩ := mem_filter.mp hb
      obtain ⟨v,hv⟩ := exists_point π e a b eq
      exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv ▸ inA⟩,hv⟩
  rw [← eq,card_map]

theorem forced_slices (A : Finset G) (S : Finset H) (a b : G)
    (only : forced S (π a) (π b)) (support : ∀ x∈A,π x∈S) [Fintype G] (full : A+A=univ) :
    slice π e A a + slice π e A b = univ := by
  apply eq_univ_of_forall
  intro v
  let y := a+b+(e v).val
  have red : π y=π a+π b := by
    simp only [y,map_add,show π (e v).val=0 from (e v).property,add_zero]
  have fact (c d : G) (hc : c∈A) (hd : d∈A) (sum : c+d=y) (ca : π c=π a) (db : π d=π b) :
      v∈slice π e A a + slice π e A b := by
    obtain ⟨u,hu⟩ := exists_point π e a c ca
    obtain ⟨w,hw⟩ := exists_point π e b d db
    refine mem_add.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu ▸ hc⟩,w,mem_filter.mpr ⟨mem_univ _,hw ▸ hd⟩,?_⟩
    apply e.injective
    apply Subtype.ext
    rw [map_add]
    change (e u).val+(e w).val=(e v).val
    change a+(e u).val=c at hu
    change b+(e w).val=d at hw
    change c+d=a+b+(e v).val at sum
    apply add_left_cancel (a:=a+b)
    calc
      _ = (a+(e u).val)+(b+(e w).val) := by abel
      _ = _ := by rw [hu,hw,sum]
  obtain ⟨c,hc,d,hd,eq⟩ := mem_add.mp (show y∈A+A from full ▸ mem_univ _)
  have row : π c+π d=π a+π b := by rw [←map_add,eq,red]
  rcases only _ (support c hc) _ (support d hd) row with ⟨h,k⟩|⟨h,k⟩
  · exact fact c d hc hd eq h k
  exact fact d c hd hc ((add_comm _ _).trans eq) k h

theorem exact_slices (A : Finset G) (S : Finset H) (a b : G)
    (only : forced S (π a) (π b)) (support : ∀ x∈A,π x∈S) [Fintype G] (full : A+A=univ)
    (tight : (part π A (π a)).card*(part π A (π b)).card=P) :
    Function.Bijective (fun v : slice π e A a × slice π e A b => (v.1:ZMod P)+(v.2:ZMod P)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro x
    obtain ⟨u,hu,v,hv,eq⟩ := mem_add.mp (show x∈slice π e A a+slice π e A b from
      forced_slices π e A S a b only support full ▸ mem_univ _)
    exact ⟨(⟨u,hu⟩,⟨v,hv⟩),eq⟩
  simp only [Fintype.card_prod,Fintype.card_coe,slice_card,ZMod.card,tight]

#print axioms slice_card
#print axioms forced_slices
#print axioms exact_slices
end Green33CyclicTileParity
