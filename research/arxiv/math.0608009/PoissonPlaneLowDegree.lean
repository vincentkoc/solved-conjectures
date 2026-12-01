import PoissonPlaneLinearInverse

/-! The canonical rank-one conjecture reduces to two high-degree power-leading images. -/

set_option pp.fullNames true

open Polynomial
namespace Arxiv.«math.0608009».LeadingCoordinates

variable {K : Type*} [Field K] [CharZero K]

noncomputable def quarterTurn : Plane K →ₐ[K] Plane K :=
  MvPolynomial.aeval (Sum.elim (fun _ => py) (fun _ => -px))

omit [CharZero K] in
theorem turn_coords : quarterTurn (K:=K) px = py ∧ quarterTurn (K:=K) py = -px := by
  simp [quarterTurn,px,py]

omit [CharZero K] in
theorem turn_bijective : Function.Bijective (quarterTurn (K:=K)) := by
  let inv : Plane K →ₐ[K] Plane K :=
    MvPolynomial.aeval (Sum.elim (fun _ => -py) (fun _ => px))
  have vx : inv px = -py := by simp [inv,px,py]
  have vy : inv py = px := by simp [inv,px,py]
  obtain ⟨tx,ty⟩ := turn_coords (K:=K)
  have e : inv.comp quarterTurn = AlgHom.id K _ := by
    apply plane_ext <;> simp [tx,ty,vx,vy]
  have e' : quarterTurn.comp inv = AlgHom.id K _ := by
    apply plane_ext <;> simp [tx,ty,vx,vy]
  exact ⟨(show Function.LeftInverse inv quarterTurn from fun p => DFunLike.congr_fun e p).injective,
    (show Function.RightInverse inv quarterTurn from fun p => DFunLike.congr_fun e' p).surjective⟩

theorem canonical_bracket (φ : Plane K →ₐ[K] Plane K) :
    IsPoissonEndomorphism φ ↔ jacobian (coords (φ px)) (coords (φ py)) = 1 := by
  rw [isPoissonEndomorphism_one_iff, ←coords_bracket]
  constructor
  · intro h
    change coords (MvPolynomial.poissonBracket (φ px) (φ py)) = 1
    rw [show MvPolynomial.poissonBracket (φ px) (φ py) = 1 from h,map_one]
  · intro h
    have eq := congrArg (uncoords (K:=K)) h
    simpa only [uncoords_coords,map_one] using eq

theorem turn_poisson (φ : Plane K →ₐ[K] Plane K) (h : IsPoissonEndomorphism φ) :
    IsPoissonEndomorphism (φ.comp quarterTurn) := by
  rw [canonical_bracket] at h ⊢
  obtain ⟨tx,ty⟩ := turn_coords (K:=K)
  simp only [AlgHom.comp_apply,tx,ty,map_neg,jacobian] at *
  linear_combination h

theorem low_degree_bijective (φ : Plane K →ₐ[K] Plane K) (h : IsPoissonEndomorphism φ)
    (low : (coords (φ px)).natDegree ≤ 1 ∨ (coords (φ py)).natDegree ≤ 1) :
    Function.Bijective φ := by
  let F := coords (φ px)
  let G := coords (φ py)
  have fg : jacobian F G = 1 := (canonical_bracket φ).mp h
  have gf : jacobian G (-F) = 1 := by
    simpa [F,G,turn_coords.1,turn_coords.2] using
      (canonical_bracket _).mp (turn_poisson φ h)
  have zer : F.natDegree ≠ 0 ∨ G.natDegree ≠ 0 := by
    by_contra! hz
    obtain ⟨f,g⟩ := hz
    rw [eq_C_of_natDegree_eq_zero f,eq_C_of_natDegree_eq_zero g] at fg
    simp [jacobian] at fg
  change F.natDegree ≤ 1 ∨ G.natDegree ≤ 1 at low
  have one : F.natDegree = 1 ∨ G.natDegree = 1 := by
    by_contra! hn
    have fp := fun gt => positive_mate_degree fg gt
    have gp : 1 < G.natDegree → 0 < F.natDegree := by
      intro gt
      simpa using positive_mate_degree gf gt
    omega
  rcases one with left | right
  · exact original_linear φ h left
  · apply (Function.Bijective.of_comp_iff φ turn_bijective).mp
    apply original_linear (φ.comp quarterTurn) (turn_poisson φ h)
    simpa [G,turn_coords.1] using right

#print axioms Arxiv.«math.0608009».LeadingCoordinates.turn_coords
#print axioms Arxiv.«math.0608009».LeadingCoordinates.turn_bijective
#print axioms Arxiv.«math.0608009».LeadingCoordinates.canonical_bracket
#print axioms Arxiv.«math.0608009».LeadingCoordinates.turn_poisson
#print axioms Arxiv.«math.0608009».LeadingCoordinates.low_degree_bijective

end Arxiv.«math.0608009».LeadingCoordinates
