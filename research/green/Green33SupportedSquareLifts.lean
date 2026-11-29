import Green33QuarticMatchingCertificate

/-! Cyclic lifts that retain the quotient support, with upper and lower
bounds differing by a constant number of labels on an explicit sequence. -/
namespace Green33ForcedLift
open Finset Green33StrictReduction Green33QuarticSeed
open scoped Pointwise

def spacing : ℕ := Nat.factorial 130
def width (t : ℕ) : ℕ := spacing*(130*t)+1
instance (t : ℕ) : NeZero (width t) := ⟨by unfold width; omega⟩
def squareCofactor (t : ℕ) : ℕ+ := ⟨(width t)^2,pow_pos (NeZero.pos _) _⟩

private theorem coprime_width (t : ℕ) : Nat.Coprime 130 ((width t)^2) := by
  apply Nat.Coprime.pow_right
  apply Nat.Coprime.symm
  rw [width,show spacing*(130*t)=130*(spacing*t) by ring,Nat.coprime_mul_left_add_left]
  decide

private def arm (t : ℕ) (v : seed × ℕ) : ZMod 130 × ZMod ((width t)^2) :=
  (v.1.val,(spacing+v.1.val.val*width t:ℕ)* (v.2 : ZMod ((width t)^2)))

private def box (t : ℕ) : Finset (ZMod 130 × ZMod ((width t)^2)) :=
  ((univ : Finset seed) ×ˢ range (spacing+width t)).image (arm t)

private theorem pair_hit (t : ℕ) (a b : seed) (diff : a≠b) (z : ZMod ((width t)^2)) :
    ∃ i<spacing+width t, ∃ j<spacing+width t, (arm t (a,i)).2+(arm t (b,j)).2=z := by
  have hit (x y : seed) (lt : x.val.val < y.val.val) := Green33StrictCoverLift.progression_pair
    (Q:=width t) (l:=130*t) (Nat.factorial_pos 130) lt
    (Nat.dvd_factorial (Nat.sub_pos_of_lt lt) (by have v:=y.val.val_lt;omega) : y.val.val-x.val.val ∣ spacing)
    rfl z
  have ne : a.val.val ≠ b.val.val := fun h => diff (Subtype.ext (ZMod.val_injective _ h))
  rcases lt_or_gt_of_ne ne with less|more
  · exact hit a b less
  · obtain ⟨j,hj,i,hi,h⟩ := hit b a more
    exact ⟨i,hi,j,hj,by simpa only [add_comm (arm t (b,j)).2] using (show (arm t (b,j)).2+(arm t (a,i)).2=z from h)⟩

private theorem box_strict (t : ℕ) : StrictCover (box t) := by
  rintro ⟨z,v⟩
  obtain ⟨a,ha,b,hb,ab,add⟩ := seed_strict z
  let x : seed := ⟨a,ha⟩
  let y : seed := ⟨b,hb⟩
  obtain ⟨i,hi,j,hj,sum⟩ := pair_hit t x y (fun h => ab (congrArg Subtype.val h)) v
  exact ⟨arm t (x,i),mem_image_of_mem _ (mem_product.mpr ⟨mem_univ _,mem_range.mpr hi⟩),
    arm t (y,j),mem_image_of_mem _ (mem_product.mpr ⟨mem_univ _,mem_range.mpr hj⟩),
    fun h => ab (congrArg Prod.fst h),Prod.ext add sum⟩

private theorem ordinary_of_strict {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {B : Finset G} (strict : StrictCover B) : B+B=univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨u,hu,v,hv,_,sum⟩ := strict x
  exact mem_add.mpr ⟨u,hu,v,hv,sum⟩

theorem supported_square_lift (t : ℕ) :
    ∃ A : Finset (ZMod (130*(width t)^2)), StrictCover A ∧
      (∀ a∈A, reduce130 (squareCofactor t) a∈seed) ∧
      18*width t ≤ A.card ∧ A.card ≤ 18*(spacing+width t) := by
  let e := ZMod.chineseRemainder (coprime_width t)
  let A := (box t).map e.symm.toEmbedding
  have strict : StrictCover A := by
    intro z
    obtain ⟨a,ha,b,hb,ne,sum⟩ := box_strict t (e z)
    exact ⟨e.symm a,mem_map.mpr ⟨a,ha,rfl⟩,e.symm b,mem_map.mpr ⟨b,hb,rfl⟩,
      fun h => ne (e.symm.injective h),by rw [←map_add,sum,e.symm_apply_apply]⟩
  have project (z : ZMod (130*(width t)^2)) : reduce130 (squareCofactor t) z=(e z).1 := by
    have nat (k : ℕ) : reduce130 (squareCofactor t) k=(e k).1 := by
      change (ZMod.castHom (dvd_mul_right 130 ((width t)^2)) (ZMod 130)) (k:ZMod (130*(width t)^2))=(e k).1
      rw [map_natCast,map_natCast]
      rfl
    have h := nat z.val
    change (ZMod.castHom (dvd_mul_right 130 ((width t)^2)) (ZMod 130)) (z.val : ZMod (130*(width t)^2))=(e (z.val : ZMod (130*(width t)^2))).1 at h
    rw [ZMod.natCast_zmod_val] at h
    exact h
  have support : ∀ a∈A, reduce130 (squareCofactor t) a∈seed := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    change reduce130 (squareCofactor t) (e.symm x)∈seed
    rw [project,e.apply_symm_apply]
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact v.1.property
  refine ⟨A,strict,support,?_,?_⟩
  · have lower := quartic_size (squareCofactor t) A (ordinary_of_strict strict) support
    change 18*Real.sqrt ((width t ^ 2 : ℕ):ℝ) ≤ A.card at lower
    rw [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)] at lower
    exact_mod_cast lower
  · have sz : seed.card=18 := by decide +kernel
    calc
      A.card = (box t).card := card_map _
      _ ≤ ((univ : Finset seed) ×ˢ range (spacing+width t)).card := card_image_le
      _ = _ := by simp [sz]

#print axioms supported_square_lift
end Green33ForcedLift
