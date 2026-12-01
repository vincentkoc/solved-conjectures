import Erdos722ErasedParallelClassRepair
import Erdos722PencilEmbeddingTransport
import Erdos722EmbeddingPencilOrders

/-! Actual source blocks that remain tested when one affine direction
is omitted. The projective pole is infinity in the chosen chart. -/
namespace Erdos722.ErasedDirections
open OnePoint Finset SublinePencils SublineEmbeddings
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

def visible (E : Subfield K) (d : K) (B : Finset (OnePoint K)) : Prop :=
  ∃ x y : K,(↑x : OnePoint K)∈B ∧ (↑y : OnePoint K)∈B ∧ y-x∉axis E 0 d

def partialPencil (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (u : OnePoint K ↪ OnePoint L) (d : K) : Prop :=
  ∀ B∈design E,∞∈B → visible E d B → B.map u∈design F

omit [DecidableEq K] [Fintype K] in
theorem untested_direction_nonzero (E : Subfield K) (x d : K) (h : x∉axis E 0 d) : x≠0 :=
  fun eq ↦ h ⟨0,by simp [eq]⟩

theorem partial_pencil_orders (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (proper : E≠⊤) (u : OnePoint K ↪ OnePoint L) (d : K) (d0 : d≠0) (test : partialPencil E F u d) :
    Nat.card E=Nat.card F := by
  obtain ⟨w,out⟩ := outside_axis proper d0
  obtain ⟨B,hB,hi,mem⟩ := affine_block E ((untested_direction_nonzero E w d out).symm)
  have vis : visible E d B := ⟨0,w,(mem _).mpr ⟨0,by simp⟩,(mem _).mpr ⟨1,by simp⟩,by simpa using out⟩
  have h := ((TwoPunctures.supports_of_order F.subtype _).mp (test B hB hi vis)).2
  rw [card_map,((TwoPunctures.supports_of_order E.subtype _).mp hB).2] at h
  omega

omit [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L] in
theorem affine_injection {u : OnePoint K ↪ OnePoint L} (hi : u ∞=∞) :
    ∃ f : K ↪ L,∀ x : K,u (↑x)=↑(f x) := by
  have h (x : K) : ∃ y : L,u (↑x)=↑y := by
    cases eq : u (↑x : OnePoint K) with
    | infty => exact False.elim (coe_ne_infty x (u.injective (eq.trans hi.symm)))
    | coe y => exact ⟨y,rfl⟩
  choose f hf using h
  exact ⟨⟨f,fun x y eq ↦ coe_eq_coe.mp (u.injective (by rw [hf,hf,eq]))⟩,hf⟩

omit [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L] in
theorem lift_block_membership {u : OnePoint K ↪ OnePoint L} {f : K ↪ L}
    (hi : u ∞=∞) (hf : ∀ x : K,u (↑x)=↑(f x)) (B : Finset (OnePoint K)) (z : L) :
    (↑z : OnePoint L)∈B.map u ↔ ∃ a : K,(↑a : OnePoint K)∈B ∧ f a=z := by
  constructor
  · rintro hz
    obtain ⟨p,hp,eq⟩ := mem_map.mp hz
    cases p with
    | infty => exact False.elim (infty_ne_coe z (hi.symm.trans eq))
    | coe a => exact ⟨a,hp,coe_eq_coe.mp ((hf a).symm.trans eq)⟩
  · rintro ⟨a,ha,rfl⟩
    exact hf a ▸ (mem_map' u).mpr ha

#print axioms visible
#print axioms partialPencil
#print axioms untested_direction_nonzero
#print axioms partial_pencil_orders
#print axioms affine_injection
#print axioms lift_block_membership
end Erdos722.ErasedDirections
