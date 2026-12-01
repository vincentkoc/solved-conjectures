import Erdos722PartialSublineInterpolation
import Erdos722NextImageDegree

/-! With a valid partial assignment, count the actual target points
available to the next source point and the full embeddings through each one. -/
namespace Erdos722.SublineInterpolation
open Finset OnePoint Matrix SublineEmbeddings SublinePencils
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
variable (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
variable (ef : Nat.card E=Nat.card F) (gh : Nat.card G=Nat.card H) {t s : OnePoint K} (ts : t≠s)
variable (a : GL (Fin 2) K) (b : GL (Fin 2) L) (A : Set K) (f : K →+* L) (x : K)

noncomputable def possiblePoints (t s : OnePoint K) : Finset (OnePoint L) :=
  univ.filter fun w ↦ ∃ u : solutions E G F H t s a b A f,u.val (a • (↑x : OnePoint K))=w

include ep gp ec gc ef gh ts in
theorem point_options_eq :
    possiblePoints E G F H a b A f x t s =
      (fieldOptions A f x).image (fun z : L ↦ b • (↑z : OnePoint L)) := by
  ext w
  simp only [possiblePoints,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨⟨u,tests,h⟩,rfl⟩
    obtain ⟨g,rfl,_⟩ := framed_factorization E G F H ep gp ec gc ts a b u tests h.1
    exact ⟨g x,mem_filter.mpr ⟨mem_univ _,g,(matches_interpolant a b A f g).mp h,rfl⟩,(interpolant_at a b g (↑x)).symm⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨g,ha,rfl⟩ := (mem_filter.mp hz).2
    have tests := (embedding_two_pencils E G F H ep gp ec gc ts (interpolant a b g)).mpr
      ⟨ef,gh,b*(a⁻¹.map g),g,fun p ↦ by
        change b • (a⁻¹ • p).map g=(b*(a⁻¹.map g)) • fieldEmbedding g p
        rw [OnePoint.map_smul,mul_smul]
        rfl⟩
    exact ⟨⟨_,tests,(matches_interpolant a b A f g).mpr ha⟩,interpolant_at a b g (↑x)⟩

include ep gp ec gc ef gh ts in
theorem point_options_card : (possiblePoints E G F H a b A f x t s).card=nextDegree A x := by
  rw [point_options_eq E G F H ep gp ec gc ef gh ts,
    card_image_of_injective _ (show Function.Injective (fun z : L ↦ b • (↑z : OnePoint L)) from (MulAction.injective b).comp OnePoint.coe_injective),field_options_card]

def extra_point_equiv (t s : OnePoint K) (g : K →+* L) (ha : matchesValues A f g) :
    {u : solutions E G F H t s a b A f // u.val (a • (↑x : OnePoint K))=b • (↑(g x) : OnePoint L)} ≃
      solutions E G F H t s a b (insert x A) g := by
  refine {
    toFun := fun u ↦ ⟨u.val.val,u.val.prop.1,u.val.prop.2.1,fun j hj ↦ ?_⟩
    invFun := fun u ↦ ⟨⟨u.val,u.prop.1,u.prop.2.1,fun j hj ↦ ?_⟩,u.prop.2.2 _ (Set.mem_insert x A)⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }
  · rcases Set.mem_insert_iff.mp hj with rfl|jj
    · exact u.prop
    · rw [ha j jj]
      exact u.val.prop.2.2 j jj
  · rw [←ha j hj]
    exact u.prop.2.2 j (Set.mem_insert_of_mem _ hj)

include ep gp ec gc ef gh ts in
theorem possible_point_completions (w : OnePoint L) (hw : w∈possiblePoints E G F H a b A f x t s) :
    Nat.card {u : solutions E G F H t s a b A f // u.val (a • (↑x : OnePoint K))=w}=
      Module.finrank (Subfield.closure (insert x A)) K := by
  rw [point_options_eq E G F H ep gp ec gc ef gh ts] at hw
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
  obtain ⟨g,ha,rfl⟩ := (mem_filter.mp hz).2
  obtain ⟨e⟩ := solution_parameters E G F H ep gp ec gc ef gh ts a b (insert x A) g
  rw [Nat.card_congr (extra_point_equiv E G F H a b A f x t s g ha),←Nat.card_congr e,valid_field_count]

#print axioms possiblePoints
#print axioms point_options_eq
#print axioms point_options_card
#print axioms extra_point_equiv
#print axioms possible_point_completions
end Erdos722.SublineInterpolation
