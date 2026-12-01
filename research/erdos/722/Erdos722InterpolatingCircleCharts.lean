import Erdos722ChartedFieldCompletions
import Erdos722SubfieldDataInterpolation

/-! Complete arbitrary finite point data in a chart. Distinct full circle
maps with the chosen frame correspond to distinct extending field maps. -/
namespace Erdos722.CircleInterpolation
open Finset Matrix OnePoint SublinePencils SublineEmbeddings
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

def interpolates (a : GL (Fin 2) K) (b : GL (Fin 2) L) (S : Finset K) (w : K → L)
    (u : OnePoint K ↪ OnePoint L) : Prop :=
  (∀ B∈design E,B.map u∈design F) ∧ fitsFrame a b u ∧ ∀ x∈S,u (a • (↑x : OnePoint K))=b • (↑(w x) : OnePoint L)

omit [Fintype K] [Fintype L] in
theorem charted_data (a : GL (Fin 2) K) (b : GL (Fin 2) L) (S : Finset K) (w : K → L) (f : K →+* L) :
    (∀ x∈S,charted a b f (a • (↑x : OnePoint K))=b • (↑(w x) : OnePoint L)) ↔ realizesData S w f := by
  constructor
  · intro h x hx
    have eq := h x hx
    rw [charted_at] at eq
    exact coe_eq_coe.mp (MulAction.injective b eq)
  · intro h x hx
    rw [charted_at]
    exact congrArg (fun y : L ↦ b • (↑y : OnePoint L)) (h x hx)

noncomputable def dataEquiv (ep : E≠⊤) (ec : 2<Fintype.card E) (ef : Nat.card E=Nat.card F)
    (a : GL (Fin 2) K) (b : GL (Fin 2) L) (S : Finset K) (w : K → L) :
    {f : K →+* L // realizesData S w f} ≃ {u : OnePoint K ↪ OnePoint L // interpolates E F a b S w u} := by
  let Φ : {f : K →+* L // realizesData S w f} → {u : OnePoint K ↪ OnePoint L // interpolates E F a b S w u} := fun f ↦
    ⟨charted a b f.val,charted_full E F ef a b f.val,charted_frame a b f.val,(charted_data a b S w f.val).mpr f.property⟩
  apply Equiv.ofBijective Φ
  constructor
  · intro f g eq
    exact Subtype.ext (charted_injective a b (congrArg Subtype.val eq))
  · rintro ⟨u,full,fr,good⟩
    obtain ⟨_,f,rfl⟩ := full_frame_classification E F ep ec a b full fr
    exact ⟨⟨f,(charted_data a b S w f).mp good⟩,rfl⟩

theorem value_mismatch (ep : E≠⊤) (ec : 2<Fintype.card E) (ne : Nat.card E≠Nat.card F)
    (a : GL (Fin 2) K) (b : GL (Fin 2) L) (S : Finset K) (w : K → L) :
    IsEmpty {u : OnePoint K ↪ OnePoint L // interpolates E F a b S w u} :=
  ⟨fun u ↦ ne (full_frame_classification E F ep ec a b u.property.1 u.property.2.1).1⟩

end Erdos722.CircleInterpolation

#print axioms Erdos722.CircleInterpolation.interpolates
#print axioms Erdos722.CircleInterpolation.charted_data
#print axioms Erdos722.CircleInterpolation.dataEquiv
#print axioms Erdos722.CircleInterpolation.value_mismatch
