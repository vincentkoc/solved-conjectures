import Erdos722PrimitiveGraphPencil
import Erdos722OneCirclePropagation

/-! The scalar isomorphism recovers every secant in the pencil.
One actual off-pole test then propagates to every remaining circle. -/
namespace Erdos722.ScalarGraphTests
open Set Finset OnePoint SublinePencils SublineEmbeddings TransversalGrids ErasedDirections OffPencil
variable {K L : Type*} [Field K] [Field L]
variable (E : Subfield K) (F : Subfield L)

theorem scalar_chart_secants (o v w : K) (O V W : L) (basis : Function.Surjective (point E o v w))
    (f : K → L) (σ : E ≃+* F) (rep : ∀ i j,f (point E o v w (i,j))=point F O V W (σ i,σ j))
    (x y : K) : f '' line E x y=line F (f x) (f y) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := basis x
  obtain ⟨⟨k,l⟩,rfl⟩ := basis y
  have interp (t : E) : f (point E o v w (i,j)+(t:K)*(point E o v w (k,l)-point E o v w (i,j)))=
      f (point E o v w (i,j))+(σ t:L)*(f (point E o v w (k,l))-f (point E o v w (i,j))) := by
    rw [←point_blend,rep,rep,rep,←point_blend]
    simp only [blend,map_add,map_sub,map_mul]
  ext z
  constructor
  · rintro ⟨b,⟨t,rfl⟩,rfl⟩
    exact ⟨σ t,interp t⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨t,rfl⟩ := σ.surjective h
    exact ⟨_,⟨t,rfl⟩,interp t⟩

variable [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L] [Fintype E] [Fintype F]
variable [CharP K 2] [CharP L 2]

theorem normalized_primitive_tests (q : 2<Fintype.card E) (o v w : K)
    (basis : Function.Bijective (point E o v w)) (a : E) (gen : ∀ x : E,x≠0 → ∃ n : ℕ,a^n=x)
    (u : OnePoint K ↪ OnePoint L) (hi : u ∞=∞)
    (test : ∀ B∈graphTests (fun i j ↦ point E o v w (i,j)) a,B.map u∈design F)
    (A : Finset (OnePoint K)) (ha : A∈design E) (finite : ∞∉A) (accepted : A.map u∈design F) :
    ∀ B∈design E,B.map u∈design F := by
  have quadratic : Fintype.card K=(Fintype.card E)^2 := by
    rw [←Fintype.card_congr (Equiv.ofBijective _ basis),Fintype.card_prod,pow_two]
  obtain ⟨f,hf⟩ := affine_injection hi
  obtain ⟨σ,O,V,W,rep⟩ := accepted_graph_coordinates E F q o v w basis.1 a gen u f hi hf test
  have cov := chart_covariance E F o v w O V W basis.2 f σ rep
  have pencil := secants_full_pencil E F hi hf (fun x y _ ↦ scalar_chart_secants E F o v w O V W basis.2 f σ rep x y)
  intro B hb
  by_cases inc : ∞∈B
  · exact pencil B hb inc
  · exact propagate_off_pole E F quadratic u f hf σ cov A ha finite accepted B hb inc

end Erdos722.ScalarGraphTests

#print axioms Erdos722.ScalarGraphTests.scalar_chart_secants
#print axioms Erdos722.ScalarGraphTests.normalized_primitive_tests
