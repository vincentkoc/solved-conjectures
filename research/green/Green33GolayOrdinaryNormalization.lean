import Green33GolaySystematicOrbit
import Green33ExceptionalGroupClassification

/-! Reduction of an ordinary 22-label basis to the projective normal form. -/
namespace Green33GolayAffine
open Finset Green33Multiplicity Green33ReflectionRigidity
open scoped Pointwise

private theorem unique_pair (D : Finset V) (x : V) (counts : reps D x+diagonalReps D x=2)
    {a b c d : V} (ha : a∈D) (hb : b∈D) (hc : c∈D) (hd : d∈D)
    (ab : a+b=x) (cd : c+d=x) : a=c ∨ a=d := by
  classical
  by_contra! miss
  let P := (D ×ˢ D).filter fun p : V × V => p.1+p.2=x
  have card : P.card=reps D x := rfl
  have p : (a,b)∈P := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,ab⟩
  have q : (c,d)∈P := mem_filter.mpr ⟨mem_product.mpr ⟨hc,hd⟩,cd⟩
  have ac : (a,b)≠(c,d) := fun h=>miss.1 (congrArg Prod.fst h)
  by_cases eq : a=b
  · subst b
    have diag : 0<diagonalReps D x := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,ab⟩⟩
    exact ac (card_le_one.mp (show P.card≤1 by omega) _ p _ q)
  · have flip : (b,a)∈P := mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,(add_comm b a).trans ab⟩
    have a₁ : (a,b)≠(b,a) := fun h=>eq (congrArg Prod.fst h)
    have a₂ : (b,a)≠(c,d) := fun h=>miss.2 (congrArg Prod.snd h)
    have sub : ({(a,b),(b,a),(c,d)} : Finset (V×V))⊆P := by
      intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl
      · exact p
      · exact flip
      · exact q
    have three := card_le_card sub
    simp [a₁,ac,a₂] at three
    omega

/-- After translating and applying an additive automorphism, every ordinary
basis of size at most 22 is the same 22-vector set. -/
theorem ordinary_normal_form (D : Finset V) (budget : D.card≤22) (full : D+D=univ) :
    ∃ e : V ≃+ V, ∃ t : V,D.image (fun x=>e x+t)=vectors representative := by
  classical
  have order : Fintype.card V=243 := by simp [V]
  have lb := order_bound D full
  have size : D.card=22 := by
    by_contra ne
    have h := Nat.pow_le_pow_left (show D.card≤21 by omega) 2
    rw [order] at lb
    omega
  obtain ⟨c,sym,_,profile⟩ := extremal_profile D full (by rw [order,size];decide)
  let t := -c
  have tt : t+t=c := (show ∀ c:V,-c+(-c)=c by decide +kernel) c
  let B := D.image (fun x=>x-t)
  have sz : B.card=22 := (card_image_of_injective _ (fun _ _ h=>sub_left_inj.mp h)).trans size
  have fills : B+B=univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (show z+(t+t)∈D+D by rw [full];exact mem_univ _)
    exact mem_add.mpr ⟨a-t,mem_image_of_mem _ ha,b-t,mem_image_of_mem _ hb,by linear_combination eq⟩
  have neg : ∀ x∈B,-x∈B := by
    intro _ hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have mem : a∈reflectedPart D c := sym.symm ▸ ha
    exact mem_image.mpr ⟨c-a,(mem_filter.mp mem).2,by rw [←tt];abel⟩
  have rigid : Rigid B := by
    intro x hx y hy z hz w hw nz eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    have noncenter : a+b≠c := by
      intro same
      apply nz
      rw [←tt] at same
      linear_combination same
    have raw : u+v=a+b := by
      change a-t+(b-t)=u-t+(v-t) at eq
      linear_combination -eq
    exact (unique_pair D _ (profile _ noncenter) ha hb hu hv rfl raw).imp
      (congrArg (fun x=>x-t)) (congrArg (fun x=>x-t))
  obtain ⟨e,normal⟩ := centered_orbit B sz fills neg rigid
  refine ⟨e,-e t,?_⟩
  simpa only [B,image_image,Function.comp_def,map_sub,sub_eq_add_neg,map_add,map_neg] using normal

#print axioms ordinary_normal_form
end Green33GolayAffine
