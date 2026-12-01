import Erdos722SecantsOfTwoAxes

/-! Incidence on subfield lines and the affine planes reconstructed from it. -/
namespace Erdos722.SublinePencils
open Set
variable {K : Type*} [Field K]

def line (E : Subfield K) (x y : K) := axis E x (y-x)

def preservesLines (E : Subfield K) (f : Equiv.Perm K) : Prop :=
  ∀ x y z : K,z∈line E x y ↔ f z∈line E (f x) (f y)

theorem triangle_transport {E : Subfield K} (c : E) (hc : c≠0) (h₁ : c≠1)
    {f : Equiv.Perm K} (h : preservesLines E f) (x y z p : K) :
    p∈flat E x (y-x) (z-x) ↔ f p∈flat E (f x) (f y-f x) (f z-f x) := by
  rw [secants_fill E c hc h₁,secants_fill E c hc h₁]
  constructor
  · rintro ⟨a,ha,b,hb,hp⟩
    exact ⟨f a,(h x y a).mp ha,f b,(h x z b).mp hb,(h a b p).mp hp⟩
  · rintro ⟨u,hu,v,hv,hp⟩
    obtain ⟨a,rfl⟩ := f.surjective u
    obtain ⟨b,rfl⟩ := f.surjective v
    exact ⟨a,(h x y a).mpr hu,b,(h x z b).mpr hv,(h a b p).mpr hp⟩

theorem disjoint_transport {E : Subfield K} {f : Equiv.Perm K} (h : preservesLines E f)
    {a b x y : K} (dis : Disjoint (line E a b) (line E x y)) :
    Disjoint (line E (f a) (f b)) (line E (f x) (f y)) := by
  apply Set.disjoint_left.mpr
  intro z hz hy
  obtain ⟨p,rfl⟩ := f.surjective z
  exact Set.disjoint_left.mp dis ((h a b p).mpr hz) ((h x y p).mpr hy)

/-- A line through x inside the plane of x and y that misses the y-axis is
parallel to the y-axis. -/
theorem parallel_in_flat (E : Subfield K) {x y p : K} (hp : p∈flat E 0 x y)
    (h : Disjoint (line E x p) (line E 0 y)) : p∈axis E x y := by
  obtain ⟨a,b,eq⟩ := hp
  rw [zero_add] at eq
  by_cases ha : a=1
  · exact ⟨b,by simpa [ha] using eq⟩
  · let t : E := (1-a)⁻¹
    have ne : (1-(a:K))≠0 := sub_ne_zero.mpr fun e ↦ ha (Subtype.ext e.symm)
    have inFirst : (↑(t*b):K)*y∈line E x p := by
      refine ⟨t,?_⟩
      rw [eq]
      dsimp [t]
      field_simp
      ring
    exact False.elim (Set.disjoint_left.mp h inFirst (show (↑(t*b):K)*y∈line E 0 y from
      ⟨t*b,by simp⟩))

#print axioms line
#print axioms preservesLines
#print axioms triangle_transport
#print axioms disjoint_transport
#print axioms parallel_in_flat
end Erdos722.SublinePencils
