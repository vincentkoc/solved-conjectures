import Erdos478SignedRetainedEdges

/-! # An every-prime bound on the two canonical end windows -/
namespace Erdos478.RetainedFactorials
open Finset
variable {p H : ℕ} [Fact p.Prime]

def residueImage (p : ℕ) (J : Finset ℕ) := J.image fun i => i.factorial%p

theorem residueImage_card (J : Finset ℕ) : (residueImage p J).card=(image p J).card := by
  have expr : residueImage p J=(image p J).image ZMod.val := by
    simp only [residueImage,image,image_image,Function.comp_def,ZMod.val_natCast]
  rw [expr,card_image_of_injective _ (ZMod.val_injective p)]

/-- Positive representatives from 2 through H have disjoint signed reciprocal orbits. -/
theorem interval_edges {J : Finset ℕ} (odd : p%2=1) (domain : J⊆range p) (closed : Closed p J)
    (initial : ∀ i≤H,i∈J) (large : H^2+1<p) : 7*(H-1) ≤ (image p J).card^2 := by
  classical
  by_cases hH : H<2
  · simp [show H-1=0 by omega]
  have h2 : 2≤H := by omega
  have twice := Nat.mul_le_mul_left H h2
  have hs : 2*H<p := by nlinarith
  let A := (Icc 2 H).image fun i : ℕ => (i:ZMod p)
  have sharp {i : ℕ} (h : i∈Icc 2 H) : (i:ZMod p).val=i :=
    ZMod.val_natCast_of_lt (by have := (mem_Icc.mp h).2;omega)
  have sz : A.card=H-1 := by
    dsimp [A]
    rw [card_image_of_injOn,Nat.card_Icc]
    · omega
    · intro i hi j hj eq
      exact (sharp hi).symm.trans ((congrArg ZMod.val eq).trans (sharp hj))
  have hit : A⊆Edges p J := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    have v := sharp hi
    refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
    · intro eq
      rw [eq,ZMod.val_zero] at v
      omega
    · rw [v];exact initial i up
    · rw [v];exact initial _ (by omega)
  have asym : ∀ a∈A,-a∉A := by
    intro a ha hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,eq⟩ := mem_image.mp hn
    have vi := sharp hi
    have vj := sharp hj
    have ni : (i:ZMod p)≠0 := by
      intro eq
      rw [eq,ZMod.val_zero] at vi
      have := (mem_Icc.mp hi).1
      omega
    let : NeZero (i:ZMod p) := ⟨ni⟩
    have e := congrArg ZMod.val eq
    rw [ZMod.val_neg_of_ne_zero,vi,vj] at e
    have := (mem_Icc.mp hi).2
    have := (mem_Icc.mp hj).2
    omega
  have separate : ∀ a∈A,∀ b∈A,a*b≠1 ∧ a*b≠-1 := by
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have low := Nat.mul_le_mul (mem_Icc.mp hi).1 (mem_Icc.mp hj).1
    have up := Nat.mul_le_mul (mem_Icc.mp hi).2 (mem_Icc.mp hj).2
    have lt : i*j<p-1 := by rw [pow_two] at large;omega
    rw [← Nat.cast_mul]
    have v := ZMod.val_natCast_of_lt (n:=p) (by omega : i*j<p)
    have one : (1:ZMod p).val=1 := ZMod.val_one'' (by omega)
    constructor <;> intro eq
    · rw [eq,one] at v;omega
    · let : NeZero (1:ZMod p) := ⟨one_ne_zero⟩
      rw [eq,ZMod.val_neg_of_ne_zero,one] at v;omega
  simpa only [sz] using separated_edges odd domain closed A hit asym separate

/-- Uses only positive host indices; adding 0! supplies the already present 1!. -/
theorem two_ended_every_prime (odd : p%2=1) (large : H^2+1<p) (pos : 0 < H) :
    7*(H-1) ≤ (residueImage p (Icc 1 H ∪ Icc (p-1-H) (p-1))).card^2 := by
  let U := Icc 1 H ∪ Icc (p-1-H) (p-1)
  let J := insert 0 U
  have lt : H<p := by nlinarith [Nat.mul_le_mul_left H pos]
  have dom : J⊆range p := by
    intro i hi
    simp only [J,U,mem_insert,mem_union,mem_Icc,mem_range] at hi ⊢
    omega
  have closed : Closed p J := by
    intro i hi
    simp only [J,U,mem_insert,mem_union,mem_Icc] at hi ⊢
    omega
  have pre (i : ℕ) (hi : i≤H) : i∈J := by
    simp only [J,U,mem_insert,mem_union,mem_Icc]
    omega
  have one : 1∈U := mem_union_left _ (mem_Icc.mpr ⟨by decide,pos⟩)
  have e : image p J=image p U := by
    change (insert 0 U).image (fun i => (i.factorial:ZMod p))=U.image (fun i => (i.factorial:ZMod p))
    rw [image_insert,insert_eq_of_mem]
    exact mem_image.mpr (show ∃ i∈U, (i.factorial:ZMod p)=(Nat.factorial 0:ZMod p) from ⟨1,one,rfl⟩)
  rw [residueImage_card,← show image p J=image p (Icc 1 H ∪ Icc (p-1-H) (p-1)) from e]
  exact interval_edges odd dom closed pre large

#print axioms interval_edges
#print axioms two_ended_every_prime
end Erdos478.RetainedFactorials
