import Erdos722TwoPencilEmbeddings
import Erdos722GeneratedAnchorCoordinates

/-! Prescribing the images of an ordered frame leaves precisely a
field embedding, even when the two pencils are tested at other points. -/
namespace Erdos722.SublineInterpolation
open Matrix OnePoint SublineEmbeddings SublinePencils
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]

def interpolant (a : GL (Fin 2) K) (b : GL (Fin 2) L) (f : K →+* L) :=
  changeCharts a⁻¹ (fieldEmbedding f) b

theorem interpolant_at (a : GL (Fin 2) K) (b : GL (Fin 2) L) (f : K →+* L) (x : OnePoint K) :
    interpolant a b f (a • x)=b • fieldEmbedding f x := by
  change b • fieldEmbedding f (a⁻¹ • a • x)=_
  rw [inv_smul_smul]

def carriesFrame (a : GL (Fin 2) K) (b : GL (Fin 2) L) (u : OnePoint K ↪ OnePoint L) :=
  u (a • ∞)=b • ∞ ∧ u (a • (↑(0:K) : OnePoint K))=b • (↑(0:L) : OnePoint L) ∧
    u (a • (↑(1:K) : OnePoint K))=b • (↑(1:L) : OnePoint L)

theorem interpolant_frame (a : GL (Fin 2) K) (b : GL (Fin 2) L) (f : K →+* L) :
    carriesFrame a b (interpolant a b f) := by
  refine ⟨interpolant_at a b f ∞,?_,?_⟩
  · rw [interpolant_at]
    exact congrArg (fun x : L ↦ b • (↑x : OnePoint L)) (map_zero f)
  · rw [interpolant_at]
    exact congrArg (fun x : L ↦ b • (↑x : OnePoint L)) (map_one f)

theorem interpolant_injective (a : GL (Fin 2) K) (b : GL (Fin 2) L) : Function.Injective (interpolant a b) := by
  intro f g h
  ext x
  have he := congrArg (fun u : OnePoint K ↪ OnePoint L ↦ u (a • (↑x : OnePoint K))) h
  rw [interpolant_at,interpolant_at] at he
  exact coe_eq_coe.mp (MulAction.injective b he)

variable [Fintype K] [Fintype L]

theorem framed_factorization
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
    {t s : OnePoint K} (ts : t≠s) (a : GL (Fin 2) K) (b : GL (Fin 2) L) (u : OnePoint K ↪ OnePoint L)
    (tests : mapsPencil E F u t ∧ mapsPencil G H u s) (frame : carriesFrame a b u) :
    ∃! f : K →+* L,interpolant a b f=u := by
  obtain ⟨ef,gh,g,f,rep⟩ := (embedding_two_pencils E G F H ep gp ec gc ts _).mp tests
  have loc := (embedding_two_pencils E G F H ep gp ec gc ((MulAction.injective a).ne (infty_ne_coe (0:K))) _).mpr
    ⟨ef,gh,g,f,rep⟩
  let v := changeCharts a u b⁻¹
  have vi : v ∞=∞ := inv_smul_eq_iff.mpr frame.1
  have vz : v (↑(0:K))=↑(0:L) := inv_smul_eq_iff.mpr frame.2.1
  have vo : v (↑(1:K))=↑(1:L) := inv_smul_eq_iff.mpr frame.2.2
  obtain ⟨h,hh⟩ := normalized_embedding_rigidity E G F H ep gp ec gc v vi vz vo
    (maps_changeCharts E F a u b⁻¹ ∞ loc.1) (maps_changeCharts G H a u b⁻¹ (↑(0:K)) loc.2)
  have eq : interpolant a b h=u := by
    ext x
    have hx := congrArg (fun w : OnePoint K ↪ OnePoint L ↦ w (a⁻¹ • x)) hh
    change b⁻¹ • u (a • a⁻¹ • x)=_ at hx
    rw [smul_inv_smul] at hx
    exact (inv_smul_eq_iff.mp hx).symm
  exact ⟨h,eq,fun z hz ↦ interpolant_injective a b (hz.trans eq.symm)⟩

#print axioms interpolant
#print axioms interpolant_at
#print axioms carriesFrame
#print axioms interpolant_frame
#print axioms interpolant_injective
#print axioms framed_factorization
end Erdos722.SublineInterpolation
