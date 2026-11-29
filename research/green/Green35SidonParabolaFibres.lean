import Mathlib

/-! Ordered representations by the parabolas of Cilleruelo, Ruzsa and Vinuesa,
including the contribution of their common origin. -/
namespace Green35SidonParabolas
open Finset
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def point (u x : F) : F×F := (x,x^2/u)

def pairInputs (u v a b : F) : Finset F :=
  univ.filter fun x => x^2/u+(a-x)^2/v=b

/-- Count pairs by completing the square. Opposite slopes are excluded. -/
theorem pair_count (odd : ringChar F≠2) {u v : F} (hu : u≠0) (hv : v≠0) (hs : u+v≠0)
    (a b : F) :
    ((pairInputs u v a b).card:ℤ)=1+quadraticChar F (u*v)*quadraticChar F ((u+v)*b-a^2) := by
  classical
  let d := u*v*((u+v)*b-a^2)
  have eqv (x : F) : x^2/u+(a-x)^2/v=b ↔ ((u+v)*x-u*a)^2=d := by
    dsimp only [d]
    constructor
    · intro h
      field_simp [hu,hv] at h
      linear_combination (u+v)*h
    · intro h
      field_simp [hu,hv]
      apply mul_left_cancel₀ hs
      linear_combination h
  have count := quadraticChar_card_sqrts odd d
  have undo (z : F) : (u+v)*((z+u*a)/(u+v))-u*a=z := by field_simp [hs];ring
  have card : (pairInputs u v a b).card=({z : F | z^2=d}.toFinset).card := by
    apply card_nbij' (fun x => (u+v)*x-u*a) (fun z => (z+u*a)/(u+v))
    · intro x hx
      exact Set.mem_toFinset.mpr ((eqv x).mp (mem_filter.mp hx).2)
    · intro z hz
      change (z+u*a)/(u+v) ∈ pairInputs u v a b
      refine mem_filter.mpr ⟨mem_univ _,(eqv _).mpr ?_⟩
      have e := Set.mem_toFinset.mp hz
      change z^2=d at e
      rwa [undo]
    · intro x _;field_simp [hs];ring
    · intro z _;exact undo z
  rw [card,count]
  simp only [d,map_mul]
  ring

/-- Store the common origin once and index every other point by its unique slope. -/
def basis (U : Finset F) : Finset (F×F) :=
  insert 0 ((U ×ˢ (univ.erase 0)).image (fun w => point w.1 w.2))

theorem basis_card (U : Finset F) (units : ∀ u∈U,u≠0) :
    (basis U).card=1+U.card*(Fintype.card F-1) := by
  classical
  let Q := U ×ˢ (univ.erase (0:F))
  have inj : Set.InjOn (fun w : F×F => point w.1 w.2) Q := by
    rintro ⟨u,x⟩ hx ⟨v,y⟩ hy eq
    obtain ⟨um,xm⟩ := mem_product.mp hx
    obtain ⟨vm,ym⟩ := mem_product.mp hy
    have xy : x=y := congrArg Prod.fst eq
    subst y
    have ordinate : x^2/u=x^2/v := congrArg Prod.snd eq
    have cross := (div_eq_div_iff (units _ um) (units _ vm)).mp ordinate
    have nz : x≠0 := ne_of_mem_erase xm
    exact Prod.ext (mul_left_cancel₀ (pow_ne_zero 2 nz) cross).symm rfl
  have origin : (0:F×F)∉Q.image (fun w => point w.1 w.2) := by
    intro h
    obtain ⟨⟨u,x⟩,hx,e⟩ := mem_image.mp h
    exact (ne_of_mem_erase (mem_product.mp hx).2) (congrArg Prod.fst e)
  change (insert _ (Q.image _)).card=_
  rw [card_insert_of_notMem origin,card_image_of_injOn inj]
  simp [Q,card_erase_of_mem,add_comm]

/-- Representations in the plane are indexed by the first endpoint. -/
def ordered (A : Finset (F×F)) (z : F×F) : Finset (F×F) := A.filter (fun w => z-w∈A)

private theorem mem_basis_curve {U : Finset F} (nonempty : U.Nonempty) {w : F×F}
    (hw : w∈basis U) : ∃ u∈U,w.2=w.1^2/u := by
  rcases mem_insert.mp hw with rfl|other
  · obtain ⟨u,hu⟩ := nonempty
    exact ⟨u,hu,by simp⟩
  · obtain ⟨⟨u,x⟩,hx,rfl⟩ := mem_image.mp other
    exact ⟨u,(mem_product.mp hx).1,rfl⟩

/-- Summing over slope labels counts every actual ordered pair. -/
theorem ordered_le_labelled (U : Finset F) (nonempty : U.Nonempty) (a b : F) :
    (ordered (basis U) (a,b)).card≤∑ u ∈ U,∑ v ∈ U,(pairInputs u v a b).card := by
  classical
  let V (u v : F) := (pairInputs u v a b).image (point u)
  have cover : ordered (basis U) (a,b) ⊆ U.biUnion (fun u => U.biUnion (V u)) := by
    intro w hw
    obtain ⟨first,second⟩ := mem_filter.mp hw
    obtain ⟨u,hu,one⟩ := mem_basis_curve nonempty first
    obtain ⟨v,hv,two⟩ := mem_basis_curve nonempty second
    change b-w.2=(a-w.1)^2/v at two
    refine mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨w.1,?_,?_⟩⟩⟩
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [←one,←two];ring
    · exact Prod.ext rfl one.symm
  exact (card_le_card cover).trans (card_biUnion_le.trans (sum_le_sum (fun u _ =>
    card_biUnion_le.trans (sum_le_sum (fun v _ => card_image_le)))))

omit [Fintype F] in
/-- The first-coordinate parametrization counts the ordinary Cartesian-product
fibre, with the diagonal included. -/
theorem ordered_pair_card (A : Finset (F×F)) (z : F×F) :
    ((A ×ˢ A).filter (fun w => w.1+w.2=z)).card=(ordered A z).card := by
  apply card_nbij' Prod.fst (fun w => (w,z-w))
  · rintro ⟨x,y⟩ h
    obtain ⟨xy,sum⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp xy
    have eq : z-x=y := by rw [←sum];abel
    exact mem_filter.mpr ⟨hx,eq ▸ hy⟩
  · intro x h
    obtain ⟨hx,hz⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,by change x+(z-x)=z;abel⟩
  · rintro ⟨x,y⟩ h
    have sum := (mem_filter.mp h).2
    have eq : z-x=y := by rw [←sum];abel
    exact congrArg (fun v => (x,v)) eq
  · intro x _;rfl

#print axioms ordered_pair_card
#print axioms ordered_le_labelled
#print axioms pair_count
#print axioms basis_card
end Green35SidonParabolas
