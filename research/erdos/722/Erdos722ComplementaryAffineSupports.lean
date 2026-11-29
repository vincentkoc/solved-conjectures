import Erdos722UniqueMotionGauge

/-! # Recovering a common linear action from complementary affine supports -/
namespace Erdos722.MotionNormalizer
open Equiv Finset FourPoint MaximalMotions
open scoped Classical
noncomputable section
variable {d : ℕ}

abbrev Aff (f : Cube d → Fibre) := Offset (cubeRule d) f

/-- If two affine fields have complementary supports, the first is constant
on its support as soon as the other has one nonzero value. -/
theorem complementary_support {u v : Cube d → Fibre} (hu : Aff u) (hv : Aff v)
    (comp : ∀ x, u x=0 ↔ v x≠0) {x y z : Cube d}
    (hx : u x≠0) (hy : u y≠0) (hz : u z=0) : u x=u y := by
  have van {i} (hi : u i≠0) : v i=0 := by
    by_contra h
    exact hi ((comp i).mpr h)
  have nonzero : v (x+y+z)≠0 := by
    change v ((cubeRule d).complete x y z)≠0
    rw [hv x y z,van hx,van hy,zero_add,zero_add]
    exact (comp z).mp hz
  have eq := (comp _).mpr nonzero
  change u ((cubeRule d).complete x y z)=0 at eq
  rw [hu x y z,hz,add_zero] at eq
  calc u x = u x+(u y+u y) := by rw [fibre_double,add_zero]
       _ = u y := by rw [←add_assoc,eq,zero_add]

/-- A permuted local gauge sends every affine word to an affine word. -/
def Carries (b : Perm (Cube d)) (g : Cube d → (Fibre ≃+ Fibre)) :=
  ∀ f, Aff f → ∃ u, Aff u ∧ ∀ x,u (b x)=g x (f x)

private theorem indicator_aff (i : Option (Fin d)) (a : Fibre) :
    Aff (fun x => bit i x • a) := by
  intro x y z
  change bit i (x+y+z) • a=_
  rw [bit_triple,add_smul,add_smul]

private theorem complement_aff (i : Option (Fin d)) (a : Fibre) :
    Aff (fun x => a+bit i x • a) := by
  intro x y z
  change a+bit i (x+y+z) • a=(a+bit i x • a)+(a+bit i y • a)+(a+bit i z • a)
  rw [bit_triple,add_smul,add_smul]
  have h := fibre_double a
  calc _ = (a+a)+(a+(bit i x • a+bit i y • a+bit i z • a)) := by rw [h,zero_add]
       _ = _ := by ac_rfl

private theorem same_direction {b : Perm (Cube d)} {g : Cube d → (Fibre ≃+ Fibre)}
    (h : Carries b g) (hd : 2≤d) (i : Option (Fin d)) (a : Fibre)
    {x y : Cube d} (hx : bit i x=1) (hy : bit i y=1) : g x a=g y a := by
  by_cases az : a=0
  · simp [az]
  obtain ⟨u,hu,eu⟩ := h _ (indicator_aff i a)
  obtain ⟨v,hv,ev⟩ := h _ (complement_aff i a)
  obtain ⟨j,ij,_⟩ := third_index hd i i
  have outside : bit i (mark j)=0 := by simp [bit_mark,ij]
  have pair : ∀ w, u w=0 ↔ v w≠0 := by
    intro w
    obtain ⟨s,rfl⟩ := b.surjective w
    have dich := (show ∀ z : ZMod 2,z=0 ∨ z=1 by decide) (bit i s)
    rcases dich with hz|ho
    · simp [eu,ev,hz,az]
    · simp [eu,ev,ho,az,fibre_double]
  have onX : u (b x)=g x a := by simp [eu,hx]
  have onY : u (b y)=g y a := by simp [eu,hy]
  have off : u (b (mark j))=0 := by simp [eu,outside]
  rw [←onX,←onY]
  apply complementary_support hu hv pair (z:=b (mark j)) _ _ off
  · simpa [onX] using az
  · simpa [onY] using az

theorem common_linear_part {b : Perm (Cube d)} {g : Cube d → (Fibre ≃+ Fibre)}
    (h : Carries b g) (hd : 2≤d) (x : Cube d) : g x=g 0 := by
  apply AddEquiv.ext
  intro a
  obtain ⟨i,hi⟩ := some_active x
  obtain ⟨y,hn,hj⟩ := common_pair hd none i
  exact (same_direction h hd i a hi hj).trans
    (same_direction h hd none a hn (by simpa [mark] using (bit_mark (d:=d) none none)))

/-- The induced permutation of the binary base preserves affine completion. -/
theorem affine_base {b : Perm (Cube d)} {g : Cube d → (Fibre ≃+ Fibre)}
    (h : Carries b g) (hd : 2≤d) (x y z : Cube d) : b (x+y+z)=b x+b y+b z := by
  let w := b.symm (b x+b y+b z)
  have hw : b w=b x+b y+b z := b.apply_symm_apply _
  suffices same : w=x+y+z by rw [←same,hw]
  funext i
  let f (s : Cube d) : Fibre := (s i,0)
  have hf : Aff f := by intro l m n; exact Prod.ext rfl (by simp [f])
  obtain ⟨u,hu,eq⟩ := h f hf
  have ev (s : Cube d) : u (b s)=g 0 (f s) := (eq s).trans (by rw [common_linear_part h hd s])
  have e : g 0 (f w)=g 0 (f x+f y+f z) := by
    rw [←ev w,hw,map_add,map_add,←ev x,←ev y,←ev z]
    exact hu (b x) (b y) (b z)
  exact congrArg Prod.fst ((g 0).injective e)

#print axioms affine_base
#print axioms complementary_support
#print axioms common_linear_part
end
end Erdos722.MotionNormalizer
