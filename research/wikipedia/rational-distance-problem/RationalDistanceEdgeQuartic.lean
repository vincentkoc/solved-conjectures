import RationalDistanceEdgeGaps

/-! The third corner on a fixed pair of integer hypotenuse gaps. -/

set_option pp.fullNames true

namespace RationalDistanceProblem.Edge

def horizontal {R : Type*} [CommRing R] (k l Y : R) : R := l*(Y^2-k^2)

def vertical {R : Type*} [CommRing R] (k l Y : R) : R :=
  (k+l)*Y^2-2*k*l*Y-k*l*(k+l)

/-- The integral quartic for a third rational distance after denominators are cleared. -/
def quartic {R : Type*} [CommRing R] (k l Y : R) : R :=
  horizontal k l Y ^ 2 + vertical k l Y ^ 2

theorem scaled_legs {q x y a b : ℤ} (h : Bottom q x y a b) :
    let k := a-x
    let l := b-(q-x)
    horizontal k l y = 2*k*l*x ∧ vertical k l y = 2*k*l*(q-y) := by
  dsimp only
  obtain ⟨_,_,h₀,_⟩ := gaps h
  constructor
  · unfold horizontal
    linear_combination -(b-(q-x))*h₀
  · unfold vertical
    linear_combination height_identity h

theorem third_corner {q x y a b u : ℤ} (h : Bottom q x y a b)
    (hu : u^2=x^2+(q-y)^2) :
    quartic (a-x) (b-(q-x)) y = (2*(a-x)*(b-(q-x))*u)^2 := by
  obtain ⟨hx,hy⟩ := scaled_legs h
  unfold quartic
  rw [hx,hy]
  linear_combination -(2*(a-x)*(b-(q-x)))^2*hu

end RationalDistanceProblem.Edge

#print axioms RationalDistanceProblem.Edge.third_corner
