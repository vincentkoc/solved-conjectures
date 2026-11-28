import Erdos722FullFillingBurnside

/-! # Nonzero translations and the full point group of a fixed-path filling -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

def motions {d : ℕ} (M : Matching (Cube d)) (a : AllFillings d) :=
  (univ : Finset (Cube d → Fibre)).filter fun t => t≠0 ∧ Preserves M t a

theorem preserves_iff_translate {d : ℕ} (M : Matching (Cube d)) (a : AllFillings d) (t : Cube d → Fibre) :
    Preserves M t a ↔ translateFill a t=a := by
  change (pointForm 1 1 t).finsetCongr.finsetCongr (fullRule d M a).blocks=_ ↔ _
  rw [translated_blocks]
  exact ⟨full_recovery d _ _ _,fun h => congrArg (fun b => (fullRule d M b).blocks) h⟩

theorem motions_class {d : ℕ} (hd : 3≤d) {a b : AllFillings d}
    (eq : fillingClass d hd a=fillingClass d hd b) :
    motions (pathArray d hd) a=motions (pathArray d hd) b := by
  obtain ⟨s,rfl⟩ := (filling_class_iff hd a b).mp eq
  ext t
  simp only [motions,mem_filter,mem_univ,true_and,preserves_iff_translate]
  apply and_congr_right
  intro _
  have commute (c : AllFillings d) : translateFill (translateFill c s) t=translateFill (translateFill c t) s := by
    rw [translate_add hd,translate_add hd,add_comm]
  rw [commute]
  constructor
  · intro h;rw [h]
  · intro h
    have eq := congrArg (fun c => translateFill c s) h
    have z : s+s=0 := funext fun i => fibre_double (s i)
    simpa only [translate_add hd,add_assoc,z,add_zero,translate_zero hd] using eq

theorem all_motion_card {d : ℕ} (hd : 3≤d) (a : AllFillings d) :
    Nat.card {t // Preserves (pathArray d hd) t a}=(motions (pathArray d hd) a).card+1 := by
  let M := pathArray d hd
  let F := (univ : Finset (Cube d → Fibre)).filter fun t => Preserves M t a
  have zero : (0 : Cube d → Fibre)∈F := mem_filter.mpr ⟨mem_univ _,(preserves_iff_translate ..).mpr (translate_zero hd a)⟩
  have erase : F.erase 0=motions M a := by ext t;simp [F,motions]
  change Nat.card {t // Preserves M t a}=_
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,←erase,card_erase_of_mem zero]
  change F.card=F.card-1+1
  have := card_pos.mpr ⟨0,zero⟩
  omega

private theorem translation_injective {d : ℕ} {t u : Cube d → Fibre}
    (eq : pointForm (1 : Perm (Cube d)) 1 t=pointForm 1 1 u) : t=u := by
  funext i
  have e := congrArg Prod.snd (Equiv.congr_fun eq (i,0))
  change move 1 0+t i=move 1 0+u i at e
  exact add_left_cancel e

/-- The ordinary point automorphisms on the canonical carrier are exactly
the identity together with the motions. -/
theorem point_group_motions {d : ℕ} (hd : 3≤d) (a : AllFillings d) :
    Nat.card (automorphisms (design d hd a))=(motions (pathArray d hd) a).card+1 := by
  let M := pathArray d hd
  let D := (system d hd a).blocks
  let f (t : {t // Preserves M t a}) : automorphisms D := ⟨pointForm 1 1 t.val,t.prop⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun _ _ eq => Subtype.ext (translation_injective (congrArg Subtype.val eq))
    · intro g
      have large : 7≤(2^d-4)+4 := by
        have bound := Nat.pow_le_pow_right (by decide : 0<2) hd
        omega
      obtain ⟨t,eq⟩ := all_path_isomorphisms (pathLabels d (by omega)) large
        (full_compatible d M a) (full_compatible d M a) (path_hypotheses d hd) g.prop
      have fixed : Preserves M t a := by
        change (pointForm 1 1 t).finsetCongr.finsetCongr D=D
        rw [←eq];exact g.prop
      exact ⟨⟨t,fixed⟩,Subtype.ext eq.symm⟩
  calc
    _=Nat.card (automorphisms D) := (Nat.card_congr (automorphismRelabel (fourLabels d) D).toEquiv).symm
    _=Nat.card {t // Preserves M t a} := (Nat.card_congr (Equiv.ofBijective f bij)).symm
    _=_ := all_motion_card hd a

#print axioms motions
#print axioms preserves_iff_translate
#print axioms motions_class
#print axioms all_motion_card
#print axioms point_group_motions
end
end Erdos722.PathTransport
