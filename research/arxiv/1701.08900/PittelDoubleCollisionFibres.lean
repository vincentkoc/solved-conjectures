import PittelSharedWorkerCycles

/-! With excess two, two distinct repeated labels exhaust all the collisions. -/

set_option pp.fullNames true
open Finset

namespace Arxiv.«1701.08900».RankPatterns

theorem two_deletions {A B : Type*} [Fintype A] [Fintype B] (g : A → B)
    (hg : Function.Surjective g) (hc : Fintype.card A ≤ Fintype.card B+2)
    {u v p q : A} (huv : u≠v) (hpq : p≠q) (ha : g u=g v) (hb : g p=g q) (hab : g u≠g p) :
    Function.Injective (fun z : {z // z≠u ∧ z≠p} => g z.val) := by
  classical
  let T := {z : A // z≠u ∧ z≠p}
  have hup : u≠p := fun h => hab (congrArg g h)
  have hvp : v≠p := fun h => hab (ha.trans (congrArg g h))
  have hqu : q≠u := fun h => hab ((congrArg g h).symm.trans hb.symm)
  let g' := fun z : T => g z.val
  have surj : Function.Surjective g' := by
    intro b
    obtain ⟨z,hz⟩ := hg b
    by_cases hu : z=u
    · subst z; exact ⟨⟨v,huv.symm,hvp⟩,ha.symm.trans hz⟩
    by_cases hp : z=p
    · subst z; exact ⟨⟨q,hqu,hpq.symm⟩,hb.symm.trans hz⟩
    exact ⟨⟨z,hu,hp⟩,hz⟩
  have cardT : Fintype.card T=Fintype.card A-2 := by
    let s : Finset A := {u,p}
    have H : Fintype.card T=(univ \ s).card := by
      rw [←Fintype.card_coe]
      apply Fintype.card_congr
      exact {toFun := fun z => ⟨z.val,by simpa [s,not_or] using z.property⟩
             invFun := fun z => ⟨z.val,by
               have hn := (mem_sdiff.mp z.property).2
               exact ⟨fun he => hn (by simp [s,he]),fun he => hn (by simp [s,he])⟩⟩
             left_inv := fun _ => rfl
             right_inv := fun _ => rfl}
    rw [H,card_sdiff_of_subset (subset_univ s),card_univ]
    simp [s,hup]
  have hk := Fintype.card_le_of_surjective g' surj
  rw [cardT] at hk
  exact ((Fintype.bijective_iff_surjective_and_card g').mpr
    ⟨surj,by rw [cardT];omega⟩).1

theorem shared_names_exhausted {A B : Type*} [Fintype A] [Fintype B] (g : A → B)
    (hg : Function.Surjective g) (hc : Fintype.card A ≤ Fintype.card B+2)
    {u v p q : A} (huv : u≠v) (hpq : p≠q) (ha : g u=g v) (hb : g p=g q) (hab : g u≠g p)
    {x y : A} (hxy : x≠y) (he : g x=g y) : g x=g u ∨ g x=g p := by
  by_contra! hn
  have hx : x≠u ∧ x≠p := ⟨fun e => hn.1 (congrArg g e),fun e => hn.2 (congrArg g e)⟩
  have hy : y≠u ∧ y≠p :=
    ⟨fun e => hn.1 (he.trans (congrArg g e)),fun e => hn.2 (he.trans (congrArg g e))⟩
  have eq := two_deletions g hg hc huv hpq ha hb hab (a₁:=⟨x,hx⟩) (a₂:=⟨y,hy⟩) he
  exact hxy (congrArg Subtype.val eq)

#print axioms Arxiv.«1701.08900».RankPatterns.two_deletions
#print axioms Arxiv.«1701.08900».RankPatterns.shared_names_exhausted

end Arxiv.«1701.08900».RankPatterns
