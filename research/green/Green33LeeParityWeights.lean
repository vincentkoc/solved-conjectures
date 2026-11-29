import Green33BinaryFiberBudget
import Green33LeeTwoTorsion

/-! Each binary check sees a constrained number of odd coordinates
in every radius-two Lee covering, independently of the quotient rank. -/
namespace Green33TorsionDeficit
open Finset Green33AbelianDefect
open scoped Classical Pointwise
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem lee_parity_weight {n t:ℕ} (g:Fin n→G) (full:leeOne g+leeOne g=univ)
    (volume:2*n^2+2*n+1≤Fintype.card G+t) (φ:G→+ZMod 2) (onto:Function.Surjective φ):
    let h:=(univ.filter (fun i=>φ (g i)=1)).card
    let s:ℤ:=n-2*(h:ℤ)
    2*s^2+2*s+1≤(t:ℤ) := by
  let I (j:ZMod 2):=univ.filter (fun i=>φ (g i)=j)
  let A:=leeOne g
  let B (j:ZMod 2):=(I j).image g ∪ (I j).image (fun i=> -g i)
  have neg (z:ZMod 2):-z=z:=by rcases binary_value z with rfl|rfl <;> rfl
  have sub (j:ZMod 2) (x:G) (hx:x∈A) (q:φ x=j) : x=0 ∨ x∈B j:=by
    simp only [A,leeOne,mem_insert,mem_union,mem_image,mem_univ,true_and] at hx
    rcases hx with rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,q⟩,rfl⟩))
    rw [map_neg,neg] at q
    exact Or.inr (mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,q⟩,rfl⟩))
  have bound (j:ZMod 2):(B j).card≤2*(I j).card:=by
    have le:=(card_union_le ((I j).image g) ((I j).image (fun i=> -g i))).trans
      (Nat.add_le_add (card_image_le ..) (card_image_le ..))
    change ((I j).image g ∪ (I j).image (fun i=> -g i)).card≤_
    simpa only [two_mul] using le
  have even:(A.filter (fun a=>φ a=0)).card≤2*(I 0).card+1:=by
    apply le_trans _ ((card_insert_le 0 (B 0)).trans (Nat.add_le_add_right (bound 0) _))
    apply card_le_card;intro x hx
    exact mem_insert.mpr (sub 0 x (mem_filter.mp hx).1 (mem_filter.mp hx).2)
  have odd:(A.filter (fun a=>φ a=1)).card≤2*(I 1).card:=by
    apply le_trans _ (bound 1);apply card_le_card;intro x hx
    obtain ⟨ha,one⟩:=mem_filter.mp hx
    exact (sub 1 x ha one).resolve_left (fun z=>zero_ne_one (by rwa [z,map_zero] at one))
  have part:(I 0).card+(I 1).card=n:=by
    have eq:I 0∪I 1=univ:=by
      apply eq_univ_of_forall;intro i
      rcases binary_value (φ (g i)) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [←card_union_of_disjoint,eq,card_univ,Fintype.card_fin]
    rw [disjoint_left];intro i h v
    exact zero_ne_one (((mem_filter.mp h).2).symm.trans (mem_filter.mp v).2)
  have raw:=(odd_fiber_budget φ onto A full).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 even) odd)
  let a:ℤ:=(I 0).card;let b:ℤ:=(I 1).card
  have sum:a+b=(n:ℤ):=by dsimp [a,b];exact_mod_cast part
  have cap:2*(n:ℤ)^2+2*n+1≤2*(2*a+1)*(2*b)+t:=by dsimp [a,b];exact_mod_cast volume.trans (Nat.add_le_add_right raw t)
  change 2*((n:ℤ)-2*b)^2+2*((n:ℤ)-2*b)+1≤t
  rw [←sum] at cap ⊢;linarith only [cap]

#print axioms lee_parity_weight
end Green33TorsionDeficit
