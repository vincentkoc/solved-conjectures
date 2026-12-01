import Erdos722ProjectiveSublines
import Erdos722AffineSubfieldTransport

/-! The block through infinity and two finite points in the standard
subline design is their affine subfield line, completed by infinity. -/
namespace Erdos722.SublinePencils
open Matrix OnePoint Finset
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

noncomputable abbrev design (E : Subfield K) [Fintype E] :=
  Sublines.blocks E.subtype (Equiv.refl (OnePoint K))

/-- Forward preservation of the one pencil at a prescribed point. -/
def sendsPencil (E : Subfield K) [Fintype E] (u : Equiv.Perm (OnePoint K)) (t : OnePoint K) : Prop :=
  ∀ B∈design E,t∈B → B.map u.toEmbedding∈design E

theorem affine_block (E : Subfield K) [Fintype E] {x y : K} (hxy : x≠y) :
    ∃ B∈design E,∞∈B ∧ ∀ z : K,(↑z : OnePoint K)∈B ↔ z∈line E x y := by
  classical
  let M : Matrix (Fin 2) (Fin 2) K := !![y-x,x;0,1]
  let g := GeneralLinearGroup.mkOfDetNeZero M (by simpa [M,det_fin_two] using sub_ne_zero.mpr hxy.symm)
  refine ⟨Sublines.subline E.subtype (Equiv.refl _) g,?_,?_,?_⟩
  · simp [design,Sublines.blocks]
  · unfold Sublines.subline
    apply mem_image.mpr
    exact ⟨∞,mem_univ _,by simp [g,M,smul_infty_eq_ite]⟩
  · intro z
    unfold Sublines.subline
    simp only [Equiv.refl_symm,Equiv.refl_apply,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨p,hp⟩
      cases p with
      | infty => simp [g,M,smul_infty_eq_ite] at hp
      | coe a =>
        refine ⟨a,?_⟩
        simpa [g,M,smul_some_eq_ite,mul_comm,add_comm,eq_comm] using hp
    · rintro ⟨a,ha⟩
      exact ⟨↑a,by simp [g,M,smul_some_eq_ite,ha,mul_comm,add_comm]⟩

theorem pencil_unique (E : Subfield K) [Fintype E] {x y : K} (hxy : x≠y)
    {A B : Finset (OnePoint K)} (hA : A∈design E) (hB : B∈design E)
    (ai : ∞∈A) (ax : (↑x : OnePoint K)∈A) (ay : (↑y : OnePoint K)∈A)
    (bi : ∞∈B) (bx : (↑x : OnePoint K)∈B) (by' : (↑y : OnePoint K)∈B) : A=B := by
  classical
  let T : Finset (OnePoint K) := {∞,↑x,↑y}
  have card : T.card=3 := by simp [T,hxy]
  obtain ⟨U,_,hu⟩ := (Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))).2 T card
  exact (hu A ⟨hA,by simpa only [T,insert_subset_iff,singleton_subset_iff] using And.intro ai (And.intro ax ay)⟩).trans
    (hu B ⟨hB,by simpa only [T,insert_subset_iff,singleton_subset_iff] using And.intro bi (And.intro bx by')⟩).symm

#print axioms design
#print axioms sendsPencil
#print axioms affine_block
#print axioms pencil_unique
end Erdos722.SublinePencils
