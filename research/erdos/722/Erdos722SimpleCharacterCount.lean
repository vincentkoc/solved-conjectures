import Erdos722BinaryPeriodCharacters

/-! # Counting distinct nonzero binary characters with one common annihilating direction -/
namespace Erdos722.IndexTwoMotions
open Finset FourPoint
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem form_active {m : I → Fibre} (nz : m≠0) : ∃ x,form m x≠0 := by
  by_contra! zero
  apply nz
  rw [←mask_form m]
  funext j
  simp [mask,zero]

theorem same_kernel {m n : I → Fibre} (eq : ∀ x,form m x=0 ↔ form n x=0) : m=n := by
  rw [←mask_form m,←mask_form n]
  congr 1
  apply AddMonoidHom.ext
  intro x
  exact (show ∀ a b : ZMod 2,(a=0 ↔ b=0) → a=b by decide) _ _ (eq x)

def monoMask (c : Fibre) (S : Finset I) (i : I) : Fibre := if i∈S then c else 0

omit [Fintype I] in
theorem mono_simple (c : Fibre) (S : Finset I) : Simple (monoMask c S) := by
  obtain ⟨w,nz,hw⟩ := (by decide +kernel : ∀ c : Fibre,∃ w : Fibre,w≠0 ∧ dot c w=0) c
  refine ⟨w,nz,fun i => ?_⟩
  by_cases h : i∈S
  · simpa only [monoMask,if_pos h] using hw
  · simp [monoMask,h,dot]

theorem simple_mono {m : I → Fibre} (nz : m≠0) (simple : Simple m) :
    ∃ c : Fibre,c≠0 ∧ ∃ S : Finset I,S.Nonempty ∧ monoMask c S=m := by
  obtain ⟨i,hi⟩ : ∃ i,m i≠0 := by by_contra! h; exact nz (funext h)
  obtain ⟨w,wn,hw⟩ := simple
  let S := univ.filter fun j => m j≠0
  refine ⟨m i,hi,S,⟨i,by simp [S,hi]⟩,funext fun j => ?_⟩
  by_cases h : m j=0
  · simp [monoMask,S,h]
  · have key : ∀ a b v : Fibre,a≠0 → b≠0 → v≠0 → dot a v=0 → dot b v=0 → a=b := by decide +kernel
    simpa only [monoMask,S,mem_filter,mem_univ,true_and,if_pos h] using key _ _ _ hi h wn (hw i) (hw j)

theorem simple_count :
    ((univ : Finset (I → Fibre)).filter (fun m => m≠0 ∧ Simple m)).card=3*(2^Fintype.card I-1) := by
  let C := (univ : Finset Fibre).erase 0
  let P := (univ : Finset (Finset I)).erase ∅
  let f (p : Fibre × Finset I) := monoMask p.1 p.2
  have eq : ((univ : Finset (I → Fibre)).filter (fun m => m≠0 ∧ Simple m))=(C ×ˢ P).image f := by
    ext m
    simp only [mem_filter,mem_univ,true_and,mem_image,mem_product,mem_erase,C,P]
    constructor
    · rintro ⟨nz,ok⟩
      obtain ⟨c,hc,S,hS,e⟩ := simple_mono nz ok
      exact ⟨(c,S),⟨⟨hc,trivial⟩,hS.ne_empty,trivial⟩,e⟩
    · rintro ⟨⟨c,S⟩,⟨hc,hS⟩,rfl⟩
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hS.1
      exact ⟨fun h => hc.1 (by simpa [f,monoMask,hi] using congrFun h i),mono_simple c S⟩
  have inj : Set.InjOn f ↑(C ×ˢ P : Finset (Fibre × Finset I)) := by
    rintro ⟨c,S⟩ ha ⟨b,T⟩ hb eq
    have ps (v : Fibre × Finset I) (h : v∈C ×ˢ P) : v.1≠0 ∧ v.2≠∅ :=
      ⟨(mem_erase.mp (mem_product.mp h).1).1,(mem_erase.mp (mem_product.mp h).2).1⟩
    obtain ⟨hc,hn⟩ := ps _ ha
    obtain ⟨hb',_⟩ := ps _ hb
    have sets : S=T := by
      ext i
      have e := congrFun eq i
      change monoMask c S i=monoMask b T i at e
      by_cases s : i∈S <;> by_cases t : i∈T <;> simp [s,t,monoMask] at e ⊢
      · exact hc e
      · exact hb' e.symm
    subst T
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
    have same : c=b := by simpa [f,monoMask,hi] using congrFun eq i
    rw [same]
  rw [eq,card_image_of_injOn inj,card_product]
  simp [C,P,Fibre]

#print axioms same_kernel
#print axioms simple_mono
#print axioms simple_count
end
end Erdos722.IndexTwoMotions
