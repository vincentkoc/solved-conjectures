import Green39ManyListSelections
import Green39UniformTestFibres

/-! # Compressing a full cover with any prescribed number of adaptive test sets -/

open Finset Green39FiniteTestLists Green39ArbitraryTestGrid Green39ManyListSelections
open Green39UniformTestFibres
open scoped Classical Pointwise

namespace Green39ManySetCoverCompression

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private theorem bounded {T A : Finset G} (pick : G → G) (cert : ∀ x,x-pick x∈A)
    {n K M : ℕ} (sparse : ¬crowded K n M A) (ne : T.Nonempty) (tn : T.card ≤ n)
    (Ss : List (Finset G)) (growth : ∀ S∈Ss,(T+S).card ≤ K*T.card) (w : G) :
    fibres T M Ss (fun l => pick (w-l.sum)) := by
  induction Ss generalizing w with
  | nil => trivial
  | cons S Ss ih =>
    constructor
    · intro l _ z _
      have gs := growth S (by simp)
      let c := w-l.sum-z
      have small : (A∩({c}-S)).card < M := by
        by_contra! large
        exact sparse ⟨T,S,c,ne,tn,gs,large⟩
      apply le_trans _ small.le
      apply card_le_card_of_injOn (fun x : G => c-x)
      · intro x hx
        obtain ⟨xs,eq⟩ := mem_filter.mp hx
        have val := cert (w-(x::l).sum)
        change pick (w-(x::l).sum)=z at eq
        rw [eq] at val
        refine mem_inter.mpr ⟨?_,mem_sub.mpr ⟨c,mem_singleton_self _,x,xs,rfl⟩⟩
        convert val using 1
        simp only [List.sum_cons,c]
        abel
      · intro x _ y _ h
        exact sub_right_inj.mp h
    · intro x _
      have f : (fun l : List G => pick (w-(x::l).sum))=(fun l => pick ((w-x)-l.sum)) := by
        funext l
        simp only [List.sum_cons,sub_add_eq_sub_sub]
      rw [f]
      exact ih (fun S h => growth S (by simp [h])) (w-x)

theorem compress [Fintype G] (A T : Finset G) (Ss : List (Finset G))
    (cov : A+T=univ) (ne : T.Nonempty) {n K s H k M r v B : ℕ}
    (sparse : ¬crowded K n M A) (tn : T.card ≤ n) (growth : ∀ S∈Ss,(T+S).card ≤ K*T.card)
    (sp : 0<s) (kp : 0<k) (fit : s ≤ k) (level : H ≤ s) (sizes : ∀ S∈Ss,k ≤ S.card)
    (indexCost : Fintype.card G*T.card*(Fintype.card G)^Ss.length ≤ B)
    (thinCost : (B:ℝ)*(s^(Ss.length-1)*M).choose H*((s:ℝ)/k)^H<1)
    (rich : r*H^Ss.length < s^Ss.length) (last : Fintype.card G*(T.card-r)^v < T.card^v) :
    ∃ Us,chosen s Us Ss ∧ ∃ W ⊆ T,W.card ≤ v ∧ A+(W+Us.sum)=univ := by
  classical
  have exists_pick (a : G) : ∃ z∈T,a-z∈A := by
    obtain ⟨u,hu,z,hz,eq⟩ := mem_add.mp (show a∈A+T by rw [cov];exact mem_univ a)
    exact ⟨z,hz,by rw [←eq,add_sub_cancel_right];exact hu⟩
  choose pick target cert using exists_pick
  let f := fun (w : G) (l : List G) => pick (w-l.sum)
  obtain ⟨Us,sel,W,wt,wv,all⟩ := hit Ss (univ : Finset G) T f sp kp fit level
    Fintype.card_pos le_rfl (fun S h => ⟨sizes S h,card_le_univ S⟩) (by simpa using indexCost)
    (fun w _ => bounded pick cert sparse ne tn Ss growth w) thinCost (fun w _ l _ => target (w-l.sum))
    rich (by simpa using last)
  refine ⟨Us,sel,W,wt,wv,eq_univ_of_forall fun w => ?_⟩
  obtain ⟨l,hl,hz⟩ := all w (mem_univ w)
  exact mem_add.mpr ⟨w-l.sum-pick (w-l.sum),cert _,pick (w-l.sum)+l.sum,
    mem_add.mpr ⟨_,hz,_,sum_mem hl,rfl⟩,by abel⟩

#print axioms compress

end Green39ManySetCoverCompression
