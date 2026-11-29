import Erdos478LabelledCollisionEnergy

/-! # Ordered and unordered collisions and loss of image size -/
namespace Erdos478.ModularDecoding
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

def repeats (I : Finset ℕ) (f : ℕ → V) :=
  (I ×ˢ I).filter fun e => e.1<e.2 ∧ f e.1=f e.2

theorem agreement_count (I : Finset ℕ) (f : ℕ → V) :
    (agreement I f).card=I.card+2*(repeats I f).card := by
  let D := I.image (fun n => (n,n))
  let P := repeats I f
  let N := P.image Prod.swap
  have all : agreement I f=(D∪P)∪N := by
    ext ⟨i,j⟩
    simp only [agreement,D,P,N,repeats,mem_filter,mem_product,mem_union,mem_image]
    constructor
    · rintro ⟨⟨hi,hj⟩,eq⟩
      rcases lt_trichotomy i j with ij | rfl | ji
      · exact Or.inl (Or.inr ⟨⟨hi,hj⟩,ij,eq⟩)
      · exact Or.inl (Or.inl ⟨i,hi,rfl⟩)
      · exact Or.inr ⟨(j,i),⟨⟨hj,hi⟩,ji,eq.symm⟩,rfl⟩
    · rintro ((⟨n,hn,e⟩|⟨h,_,eq⟩)|⟨⟨a,b⟩,h,e⟩)
      · cases e;exact ⟨⟨hn,hn⟩,rfl⟩
      · exact ⟨h,eq⟩
      · cases e;exact ⟨⟨h.1.2,h.1.1⟩,h.2.2.symm⟩
  have dp : Disjoint D P := by
    apply disjoint_left.mpr
    rintro _ hd hp
    obtain ⟨n,_,rfl⟩ := mem_image.mp hd
    exact lt_irrefl n (mem_filter.mp hp).2.1
  have dn : Disjoint (D∪P) N := by
    apply disjoint_left.mpr
    rintro _ hd hn
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hn
    have ab : a<b := (mem_filter.mp hab).2.1
    rcases mem_union.mp hd with eq|ba
    · obtain ⟨n,_,eq⟩ := mem_image.mp eq
      have e₁ := congrArg Prod.fst eq
      have e₂ := congrArg Prod.snd eq
      simp only [Prod.fst_swap,Prod.snd_swap] at e₁ e₂
      omega
    · have ba : b<a := (mem_filter.mp ba).2.1
      omega
  have dc : D.card=I.card := card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)
  have nc : N.card=P.card := card_image_of_injective _ Prod.swap_injective
  rw [all,card_union_of_disjoint dn,card_union_of_disjoint dp,dc,nc]
  change I.card+P.card+P.card=I.card+2*P.card
  omega

/-- Each missed image position costs at least one increasing pair with the same output. -/
theorem loss_le_repeats (I : Finset ℕ) (f : ℕ → V) :
    I.card-(I.image f).card≤(repeats I f).card := by
  let A := I.image f
  have cover (x : ℕ) (hx : x∈I) : f x∈A := mem_image_of_mem _ hx
  have count := card_eq_sum_card_fiberwise cover
  have lower (v : V) (_ : v∈A) :
      3*(I.filter fun x => f x=v).card≤(I.filter fun x => f x=v).card^2+2 := by
    generalize (I.filter fun x => f x=v).card=n
    rcases n with _|(_|n) <;> nlinarith
  have sum := sum_le_sum lower
  rw [←mul_sum,←count,sum_add_distrib,←agreement_sum I f A cover,agreement_count] at sum
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at sum
  change 3*I.card≤I.card+2*(repeats I f).card+A.card*2 at sum
  change I.card-A.card≤_
  omega

#print axioms agreement_count
#print axioms loss_le_repeats
end
end Erdos478.ModularDecoding
