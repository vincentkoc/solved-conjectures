import Erdos722FramedSublineEmbeddings

/-! All accepted embeddings interpolating prescribed point images form
a fiber of restriction to the generated source coordinate field. -/
namespace Erdos722.SublineInterpolation
open Matrix OnePoint SublineEmbeddings SublinePencils
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]

def matchesChart (a : GL (Fin 2) K) (b : GL (Fin 2) L) (A : Set K) (y : K → L)
    (u : OnePoint K ↪ OnePoint L) :=
  carriesFrame a b u ∧ ∀ x∈A,u (a • (↑x : OnePoint K))=b • (↑(y x) : OnePoint L)

theorem matches_interpolant (a : GL (Fin 2) K) (b : GL (Fin 2) L) (A : Set K) (y : K → L) (f : K →+* L) :
    matchesChart a b A y (interpolant a b f) ↔ matchesValues A y f := by
  constructor
  · intro h x hx
    have hp := h.2 x hx
    rw [interpolant_at] at hp
    exact coe_eq_coe.mp (MulAction.injective b hp)
  · intro h
    refine ⟨interpolant_frame a b f,fun x hx ↦ ?_⟩
    rw [interpolant_at]
    exact congrArg (fun z : L ↦ b • (↑z : OnePoint L)) (h x hx)

variable [Fintype K] [Fintype L]

def solutions
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (t s : OnePoint K) (a : GL (Fin 2) K) (b : GL (Fin 2) L) (A : Set K) (y : K → L) :=
  {u : OnePoint K ↪ OnePoint L // (mapsPencil E F u t ∧ mapsPencil G H u s) ∧ matchesChart a b A y u}

theorem solution_parameters
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
    (ef : Nat.card E=Nat.card F) (gh : Nat.card G=Nat.card H) {t s : OnePoint K} (ts : t≠s)
    (a : GL (Fin 2) K) (b : GL (Fin 2) L) (A : Set K) (y : K → L) :
    Nonempty ({f : K →+* L // matchesValues A y f} ≃ solutions E G F H t s a b A y) := by
  have passing (f : K →+* L) : mapsPencil E F (interpolant a b f) t ∧ mapsPencil G H (interpolant a b f) s := by
    apply (embedding_two_pencils E G F H ep gp ec gc ts _).mpr
    refine ⟨ef,gh,b*(a⁻¹.map f),f,fun x ↦ ?_⟩
    change b • (a⁻¹ • x).map f=(b*(a⁻¹.map f)) • fieldEmbedding f x
    rw [OnePoint.map_smul,mul_smul]
    rfl
  let Φ (f : {f : K →+* L // matchesValues A y f}) : solutions E G F H t s a b A y :=
    ⟨interpolant a b f.val,passing f.val,(matches_interpolant a b A y f.val).mpr f.prop⟩
  refine ⟨Equiv.ofBijective Φ ⟨fun x z h ↦ Subtype.ext (interpolant_injective a b (congrArg Subtype.val h)),?_⟩⟩
  rintro ⟨u,test,h⟩
  obtain ⟨f,rfl,_⟩ := framed_factorization E G F H ep gp ec gc ts a b u test h.1
  exact ⟨⟨f,(matches_interpolant a b A y f).mp h⟩,rfl⟩

theorem prescribed_chart_count
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
    (ef : Nat.card E=Nat.card F) (gh : Nat.card G=Nat.card H) {t s : OnePoint K} (ts : t≠s)
    (a : GL (Fin 2) K) (b : GL (Fin 2) L) (A : Set K) (y : K → L) {c : Subfield.closure A →+* L}
    (hc : matchesAnchors A y c) :
    letI : Algebra (Subfield.closure A) L := c.toAlgebra
    Nat.card (solutions E G F H t s a b A y)=
      if Module.finrank (Subfield.closure A) K∣Module.finrank (Subfield.closure A) L
      then Module.finrank (Subfield.closure A) K else 0 := by
  obtain ⟨v⟩ := solution_parameters E G F H ep gp ec gc ef gh ts a b A y
  rw [←Nat.card_congr v]
  exact anchor_values_count A y hc

#print axioms matchesChart
#print axioms matches_interpolant
#print axioms solutions
#print axioms solution_parameters
#print axioms prescribed_chart_count
end Erdos722.SublineInterpolation
