import Erdos722RelativeRefinementIntersections
import Erdos722FiveIntersectionPermutations
import Erdos722ProjectiveSublines
import Erdos722PointedFiveBlockPermutations
import Erdos722ThinRefinementIntersections

/-! A fixed family of five-point Steiner systems realizing a near-complete intersection interval from every member. -/
namespace Erdos722.FiveIntersectionSpectrum
open Finset BlockRefinements
noncomputable section

theorem model_interval {V : Type*} [DecidableEq V] (M : Model V 3 5 17)
    (seed : M.pattern=pattern) (hm : 3≤M.master.card) (u : M.Word)
    {j : ℕ} (hj : j+84≤68*M.master.card) :
    ∃ w : M.Word, (M.blocks u ∩ M.blocks w).card=j := by
  obtain ⟨f,can,total⟩ := allocate hm hj
  let e : M.master ≃ Fin M.master.card := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨w,_,hw⟩ := M.prescribe_local_counts u (fun i => f (e i)) (fun i => by
    rw [seed]
    exact local_overlap (can (e i)))
  refine ⟨w,hw.trans ?_⟩
  exact (Fintype.sum_equiv e (fun i => f (e i)) f (fun _ => rfl)).trans total

theorem five_point_intersection_family (d : ℕ) (hd : 2≤d) :
    let v := 16^d+1
    ∃ (A : Finset (Finset (Fin v))) (F : Finset (Finset (Finset (Fin v)))),
      A.IsBlockDesign 3 17 ∧ F.Nonempty ∧
      (∀ H∈F, H.IsBlockDesign 3 5 ∧ H.card*10=v.choose 3) ∧
      (∀ H∈F, ∀ j : ℕ, j+84≤H.card → ∃ K∈F,(H∩K).card=j) ∧
      ∀ H∈F, ∀ S⊆H, (∀ P∈A,(S.filter (·⊆P)).card≤1) → ∃ K∈F,H∩K=S := by
  let v := 16^d+1
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨A,hA⟩ := Sublines.exists_prime_power_subline_design 2 4 d (by decide) (by omega)
  change A.IsBlockDesign 3 17 at hA
  let M : Model (Fin v) 3 5 17 := ⟨A,hA,pattern,pattern_design,by decide⟩
  have sz : M.master.card*680=v.choose 3 := by
    simpa only [Fintype.card_fin,show (17:ℕ).choose 3=680 by decide] using design_size M.design
  have vbig : 257≤v := by
    have h : 16^2≤16^d := Nat.pow_le_pow_right (by decide) hd
    dsimp [v]
    omega
  have hchoose := Nat.choose_le_choose 3 (show 22≤v by omega)
  have hm : 3≤M.master.card := by
    rw [show (22:ℕ).choose 3=1540 by decide] at hchoose
    omega
  have seedcard : M.pattern.card=68 := by
    have eq := design_size M.inner
    norm_num [Nat.choose] at eq
    omega
  let F := (univ : Finset M.Word).image M.blocks
  refine ⟨A,F,hA,⟨_,mem_image_of_mem _ (mem_univ (fun _ => Equiv.refl _ : M.Word))⟩,?_,?_,?_⟩
  · intro H hH
    obtain ⟨u,_,rfl⟩ := mem_image.mp hH
    refine ⟨M.ordinary u,?_⟩
    change (M.blocks u).card*10=v.choose 3
    rw [M.size,seedcard]
    omega
  · intro H hH j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hH
    rw [M.size,seedcard,Nat.mul_comm] at hj
    obtain ⟨w,hw⟩ := model_interval M rfl hm u hj
    exact ⟨_,mem_image_of_mem _ (mem_univ w),hw⟩
  · intro H hH S hS thin
    obtain ⟨u,_,rfl⟩ := mem_image.mp hH
    obtain ⟨w,hw⟩ := M.prescribe_thin_intersection u S hS (fun j => by
      apply le_trans (card_le_card ?_) (thin j.val j.property)
      intro C hC
      obtain ⟨hc,hs⟩ := mem_inter.mp hC
      exact mem_filter.mpr ⟨hs,((M.table_local j (u j)).1 C hc).1⟩) (by
        obtain ⟨g,hg⟩ := local_overlap (a:=0) (Or.inl (by decide))
        exact ⟨g,card_eq_zero.mp hg⟩) (fun B hb => by
          obtain ⟨g,eq,_⟩ := local_pointed hb
          exact ⟨g,eq⟩)
    exact ⟨_,mem_image_of_mem _ (mem_univ w),hw⟩

#print axioms model_interval
#print axioms five_point_intersection_family
end
end Erdos722.FiveIntersectionSpectrum
