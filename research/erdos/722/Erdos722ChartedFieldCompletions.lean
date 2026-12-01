import Erdos722FieldCircleCensus
import Erdos722PrescribedQuadraticCircleRecognition

/-! With the images of an arbitrary ordered source frame prescribed, a
circle embedding is a field embedding in the chosen coordinates. -/
namespace Erdos722.CircleInterpolation
open Matrix OnePoint Finset SublinePencils SublineEmbeddings OffPencil ErasedDirections
variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [DecidableEq L]

def charted (a : GL (Fin 2) K) (b : GL (Fin 2) L) (f : K →+* L) : OnePoint K ↪ OnePoint L :=
  changeCharts a⁻¹ (fieldEmbedding f) b

theorem charted_at (a : GL (Fin 2) K) (b : GL (Fin 2) L) (f : K →+* L) (x : OnePoint K) :
    charted a b f (a • x)=b • fieldEmbedding f x := by
  change b • fieldEmbedding f (a⁻¹ • a • x)=_
  rw [inv_smul_smul]

theorem charted_injective (a : GL (Fin 2) K) (b : GL (Fin 2) L) : Function.Injective (charted a b) := by
  intro f g eq
  ext x
  have h := congrArg (fun u : OnePoint K ↪ OnePoint L ↦ u (a • (↑x : OnePoint K))) eq
  rw [charted_at,charted_at] at h
  exact coe_eq_coe.mp (MulAction.injective b h)

def fitsFrame (a : GL (Fin 2) K) (b : GL (Fin 2) L) (u : OnePoint K ↪ OnePoint L) : Prop :=
  ∀ i : Fin 3,u (a • standardFrame K i)=b • standardFrame L i

theorem charted_frame (a : GL (Fin 2) K) (b : GL (Fin 2) L) (f : K →+* L) : fitsFrame a b (charted a b f) :=
  fun i ↦ (charted_at a b f _).trans (congrArg (fun z ↦ b • z) (field_frame f i))

variable [Fintype K] [Fintype L] (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem charted_full (ef : Nat.card E=Nat.card F) (a : GL (Fin 2) K) (b : GL (Fin 2) L) (f : K →+* L) :
    ∀ B∈design E,B.map (charted a b f)∈design F := by
  intro B hB
  have out := moved_member F b _ (field_maps_block E F ef f (moved_member E a⁻¹ B hB))
  simpa only [charted,changeCharts,move,Finset.map_map] using out

theorem full_frame_classification (ep : E≠⊤) (ec : 2<Fintype.card E) (a : GL (Fin 2) K) (b : GL (Fin 2) L)
    {u : OnePoint K ↪ OnePoint L} (full : ∀ B∈design E,B.map u∈design F) (fr : fitsFrame a b u) :
    Nat.card E=Nat.card F ∧ ∃ f : K →+* L,u=charted a b f := by
  let v := changeCharts a u b⁻¹
  have fix (i : Fin 3) : v (standardFrame K i)=standardFrame L i := by
    change b⁻¹ • u (a • standardFrame K i)=_
    rw [fr i,inv_smul_smul]
  have pencil (z : OnePoint K) : mapsPencil E F v z := maps_changeCharts E F a u b⁻¹ z
    (fun B hB _ ↦ full B hB)
  obtain ⟨f,hf⟩ := normalized_embedding_rigidity E E F F ep ep ec ec v (fix 0) (fix 1) (fix 2) (pencil ∞) (pencil (↑(0:K)))
  refine ⟨pencil_orders E F (pencil ∞),f,Function.Embedding.ext (fun z ↦ ?_)⟩
  obtain ⟨x,rfl⟩ := (MulAction.toPerm a).surjective z
  change u (a • x)=charted a b f (a • x)
  rw [charted_at]
  exact inv_smul_eq_iff.mp (congrArg (fun w : OnePoint K ↪ OnePoint L ↦ w x) hf)

end Erdos722.CircleInterpolation

#print axioms Erdos722.CircleInterpolation.charted
#print axioms Erdos722.CircleInterpolation.charted_at
#print axioms Erdos722.CircleInterpolation.charted_injective
#print axioms Erdos722.CircleInterpolation.fitsFrame
#print axioms Erdos722.CircleInterpolation.charted_frame
#print axioms Erdos722.CircleInterpolation.charted_full
#print axioms Erdos722.CircleInterpolation.full_frame_classification
