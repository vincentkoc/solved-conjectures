import Green33DilatedChains

/-! Outside a group of exponent three the set of labels in a fixed
tripling fiber misses a positive fraction of every near-optimal basis. -/
namespace Green33TernaryDeficit
open Finset Green33DilatedProfile
open scoped Classical Pointwise
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

def triple (x:G):G:=x+x+x

omit [Fintype G] [DecidableEq G] in
private theorem triple_add (x y:G):triple (x+y)=triple x+triple y:=by dsimp [triple];abel

theorem proper_fiber_half (t u:G) (nonzero:triple u≠0):
    2*(univ.filter (fun x:G=>triple x=t)).card≤Fintype.card G:=by
  let E:=univ.filter (fun x:G=>triple x=t)
  let S:=E.image (fun x=>x+u)
  have size:S.card=E.card:=card_image_of_injective _ (fun a b h=>add_right_cancel h)
  have dis:Disjoint E S:=by
    apply disjoint_left.mpr
    intro x hx hs
    obtain ⟨y,hy,eq⟩:=mem_image.mp hs
    have xval:= (mem_filter.mp hx).2
    have yval:= (mem_filter.mp hy).2
    change triple x=t at xval
    change triple y=t at yval
    rw [←eq,triple_add,yval] at xval
    exact nonzero (add_left_cancel (xval.trans (add_zero t).symm))
  have cap:=card_le_univ (E∪S)
  rw [card_union_of_disjoint dis,size] at cap
  change 2*E.card≤Fintype.card G
  omega

theorem proper_fiber_labels (D:Finset G) (full:D+D=univ) (z u:G) (nonzero:triple u≠0) :
    Fintype.card G≤2*D.card*(D.card-(D.filter (fun y=>triple y=z)).card):=by
  let B:=D.filter (fun y=>triple y=z)
  let E:=univ.filter (fun x:G=>triple x=z+z)
  have half:=proper_fiber_half (z+z) u nonzero
  have inc:univ\E⊆(D\B)+D:=by
    intro x hx
    have h:x∈D+D:=full.symm ▸ mem_univ x
    obtain ⟨a,ha,b,hb,eq⟩:=mem_add.mp h
    by_cases good:a∈B
    · have bad:b∉B:=by
        intro bb
        apply (mem_sdiff.mp hx).2
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        rw [←eq,triple_add,(mem_filter.mp good).2,(mem_filter.mp bb).2]
      exact mem_add.mpr ⟨b,mem_sdiff.mpr ⟨hb,bad⟩,a,ha,(add_comm ..).trans eq⟩
    · exact mem_add.mpr ⟨a,mem_sdiff.mpr ⟨ha,good⟩,b,hb,eq⟩
  have small:=(card_le_card inc).trans (card_add_le (s:=D\B) (t:=D))
  rw [card_sdiff_of_subset (subset_univ E),card_univ,
    card_sdiff_of_subset (filter_subset ..)] at small
  change Fintype.card G-E.card≤(D.card-B.card)*D.card at small
  change 2*E.card≤Fintype.card G at half
  change Fintype.card G≤2*D.card*(D.card-B.card)
  rw [mul_assoc,mul_comm D.card (D.card-B.card)]
  omega

#print axioms proper_fiber_half
#print axioms proper_fiber_labels
end Green33TernaryDeficit
