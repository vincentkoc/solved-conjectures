import Green53RegularDifferenceSpace

/-! # All prescribed colour patterns on translates of the regular directions -/

open scoped Pointwise

open scoped Classical
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
variable {U V ι : Type*} [AddCommGroup U] [Module F U] [Fintype U]
  [AddCommGroup V] [Module F V]

def polar_tuple (B : U →ₗ[F] U →ₗ[F] V) (z : ι → U) : U →ₗ[F] (ι → V) :=
  LinearMap.pi fun i => B (z i)

def pattern_target (f : U → V) (z : ι → U) (y : V) (v : ι → V) (i : ι) :=
  y + v i - (f 0 + f (z i))

theorem pattern_iff (f : U → V) (B : U →ₗ[F] U →ₗ[F] V)
    (quad : ∀ a x, f x + f (x+a) = B a x + (f 0 + f a)) (R : RegularSpace f B)
    (z : ι → U) (reg : ∀ i, z i ∈ R.directions) (y : V) (v : ι → V) :
    (∃ x, f x=y ∧ ∀ i, f (x+z i)=v i) ↔
      y ∈ Set.range f ∧ pattern_target f z y v ∈ (polar_tuple B z).range := by
  constructor
  · rintro ⟨x,hx,hv⟩
    refine ⟨⟨x,hx⟩,x,funext (fun i => ?_)⟩
    have e := quad (z i) x
    rw [hx,hv i] at e
    exact eq_sub_of_add_eq e.symm
  · rintro ⟨hy,x,hx⟩
    obtain ⟨u,hu,e⟩ := R.realizes x y hy
    refine ⟨x+u,e,fun i => ?_⟩
    have coordinate : B (z i) x = y + v i - (f 0 + f (z i)) := congrFun hx i
    have q := quad (z i) (x+u)
    rw [e,map_add,R.orthogonal _ (reg i) _ hu,add_zero,coordinate,sub_add_cancel] at q
    exact add_left_cancel q

theorem pattern_saturation (f : U → V) (B : U →ₗ[F] U →ₗ[F] V)
    (quad : ∀ a x, f x + f (x+a) = B a x + (f 0 + f a)) (R : RegularSpace f B)
    (z : ι → U) (reg : ∀ i, z i ∈ R.directions) (x : U) (y : V) (hy : y ∈ Set.range f) :
    ∃ b, f b=y ∧ ∀ i, f (b+z i)=y+(f x+f (x+z i)) := by
  apply (pattern_iff f B quad R z reg y _).mpr
  refine ⟨hy,x,funext (fun i => ?_)⟩
  change B (z i) x = y+(y+(f x+f (x+z i)))-(f 0+f (z i))
  rw [← add_assoc,ZModModule.add_self,zero_add,quad,add_sub_cancel_right]

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.polar_tuple
#print axioms Green53QuadraticProfiles.pattern_target
#print axioms Green53QuadraticProfiles.pattern_iff
#print axioms Green53QuadraticProfiles.pattern_saturation
