import Erdos722TransitiveFiniteCircles
import Erdos722SemiaffineCircleCovariance

/-! One accepted circle propagates to every off-pole circle under a
semiaffine chart embedding. The target may have arbitrary extension degree. -/
namespace Erdos722.OffPencil
open Finset OnePoint Matrix HoleGeometry SublinePencils SublineEmbeddings TransversalGrids
open scoped Classical

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]

omit [Field K] [Field L] [DecidableEq K] [DecidableEq L] in
theorem map_lift (u : OnePoint K ↪ OnePoint L) (f : K ↪ L) (hf : ∀ x : K,u (↑x)=↑(f x))
    (A : Finset K) : (liftSet A).map u=liftSet (A.map f) := by
  unfold liftSet
  rw [Finset.map_map,Finset.map_map]
  congr 1
  exact Function.Embedding.ext hf

theorem transport_scalar (f : K ↪ L) (a b : K) (c d : L) (h : ∀ x : K,f (a*x+b)=c*f x+d)
    (A : Finset K) : (scalarImage a b A).map f=scalarImage c d (A.map f) := by
  simp only [scalarImage,Finset.map_eq_image,image_image]
  congr 1
  exact funext h

variable [Fintype K] [Fintype L] [CharP K 2]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem propagate_off_pole (quadratic : Fintype.card K=(Fintype.card E)^2)
    (u : OnePoint K ↪ OnePoint L) (f : K ↪ L) (hf : ∀ x : K,u (↑x)=↑(f x))
    (σ : E ≃+* F) (cov : ∀ (a : E) (b : K),∃ d : L,∀ x : K,f ((a:K)*x+b)=(σ a:L)*f x+d)
    (A : Finset (OnePoint K)) (ha : A∈design E) (finite : ∞∉A) (accepted : A.map u∈design F)
    (B : Finset (OnePoint K)) (hb : B∈design E) (finB : ∞∉B) : B.map u∈design F := by
  let X := A.image coord
  have liftA : liftSet X=A := finite_coordinates A finite
  have memA : liftSet X∈design E := liftA ▸ ha
  obtain ⟨⟨a,b⟩,rfl,_⟩ := finite_circle_unique E quadratic X memA B hb finB
  obtain ⟨d,hd⟩ := cov a.val b
  have az : (σ a.val:L)≠0 := by exact_mod_cast ((map_ne_zero σ).mpr a.ne_zero)
  change (liftSet (scalarImage (a.val:K) b X)).map u∈design F
  rw [map_lift u f hf,transport_scalar f _ _ _ _ hd,lift_scalar _ _ az,←map_lift u f hf,liftA]
  have st := Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by rw [st.1 _ ha];omega)
  exact sends_projective F (affineMatrix _ _ az) (u x) _ accepted ((mem_map' u).mpr hx)

variable [CharP L 2]

theorem normalized_ten_tests (order : Fintype.card E=4) (o v w : K)
    (basis : Function.Bijective (point E o v w)) (u : OnePoint K ↪ OnePoint L) (hi : u ∞=∞)
    (pass : gridPass E F o v w u) (A : Finset (OnePoint K)) (ha : A∈design E)
    (finite : ∞∉A) (accepted : A.map u∈design F) : ∀ B∈design E,B.map u∈design F := by
  have quadratic : Fintype.card K=(Fintype.card E)^2 := by
    rw [←Fintype.card_congr (Equiv.ofBijective _ basis),Fintype.card_prod,pow_two]
  obtain ⟨f,hf⟩ := ErasedDirections.affine_injection hi
  obtain ⟨σ,cov⟩ := four_grid_covariance E F order o v w basis u f hi hf pass
  intro B hb
  by_cases inc : ∞∈B
  · exact normalized_grid_completion E F order o v w basis u hi pass B hb inc
  · exact propagate_off_pole E F quadratic u f hf σ cov A ha finite accepted B hb inc

end Erdos722.OffPencil

#print axioms Erdos722.OffPencil.propagate_off_pole
#print axioms Erdos722.OffPencil.normalized_ten_tests
