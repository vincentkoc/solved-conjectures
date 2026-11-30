import Erdos722LopsidedAvoidance

/-! Quantitative retention under lopsided conditioning. The first-moment
bound for a second family will be applied after conditioning on the first. -/
namespace Erdos722.ResilientOrbits
open Finset
noncomputable section
variable {I : Type*} [DecidableEq I]

theorem loss_along_subset {f : Finset I → ℝ} (mono : Antitone f) {p : I → ℝ}
    (pos : ∀ i,0≤p i) {n : ℕ}
    (step : ∀ A : Finset I,A.card<n → ∀ i∉A,f A-f (insert i A)≤2*p i*f A)
    {T S : Finset I} (sub : T⊆S) (size : S.card≤n) :
    f T-f S≤(∑ i∈S\T,2*p i)*f T := by
  have grow (W : Finset I) : W⊆S\T → f T-f (T∪W)≤(∑ i∈W,2*p i)*f T := by
    induction W using Finset.induction_on with
    | empty => simp
    | @insert i W fresh ih =>
      intro inc
      have mem := mem_sdiff.mp (inc (mem_insert_self i W))
      have subW : W⊆S\T := (subset_insert i W).trans inc
      have inside : T∪W⊆S := union_subset sub (subW.trans sdiff_subset)
      have away : i∉T∪W := by simp [mem.2,fresh]
      have strict : T∪W ⊂ S := lt_of_le_of_ne inside (fun eq => away (eq ▸ mem.1))
      have cost := step (T∪W) ((card_lt_card strict).trans_le size) i away
      have upper := mul_le_mul_of_nonneg_left
        (mono (show T⊆T∪W from subset_union_left)) (mul_nonneg (by norm_num : (0:ℝ)≤2) (pos i))
      rw [union_insert,sum_insert fresh,add_mul]
      linarith only [ih subW,cost,upper]
  simpa only [union_sdiff_of_subset sub] using grow (S\T) Subset.rfl

theorem conditional_loss {f : Finset I → ℝ} {N : I → Finset I} {p : I → ℝ}
    (nonneg : ∀ S,0≤f S) (mono : Antitone f) (pos : ∀ i,0≤p i)
    (near : ∀ i,(∑ j∈N i,2*p j)≤1/2)
    (remote : ∀ S i,i∉S → f S-f (insert i S)≤p i*f (S\N i))
    (S : Finset I) (i : I) (hi : i∉S) : f S-f (insert i S)≤2*p i*f S := by
  suffices h : ∀ n,∀ A : Finset I,A.card=n → ∀ j∉A,f A-f (insert j A)≤2*p j*f A from
    h _ S rfl i hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A size j outside
    let T := A\N j
    have used := loss_along_subset mono pos (n:=n) (fun B hb k hk => ih _ hb B rfl k hk)
      (T:=T) (S:=A) sdiff_subset size.le
    have part : A\T⊆N j := by
      intro x hx
      by_contra hn
      exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,hn⟩)
    have mass := (sum_le_sum_of_subset_of_nonneg part (fun j _ _ => mul_nonneg (by norm_num : (0:ℝ)≤2) (pos j))).trans (near j)
    have half := mul_le_mul_of_nonneg_right mass (nonneg T)
    have scale := mul_le_mul_of_nonneg_left (show f T≤2*f A by linarith) (pos j)
    exact (remote A j outside).trans (by dsimp [T] at scale;linarith only [scale])

/-- If the removed neighbours have total doubled charge at most η, conditioning
on avoidance increases the probability of a new marked event by at most 1/(1−η). -/
theorem transfer_remote_count {f : Finset I → ℝ} {N : I → Finset I} {p : I → ℝ}
    (nonneg : ∀ S,0≤f S) (mono : Antitone f) (pos : ∀ i,0≤p i)
    (near : ∀ i,(∑ j∈N i,2*p j)≤1/2)
    (remote : ∀ S i,i∉S → f S-f (insert i S)≤p i*f (S\N i))
    (S B : Finset I) (η w h : ℝ) (eta : η<1) (wh : 0≤w)
    (load : (∑ i∈B,2*p i)≤η) (hit : h≤w*f (S\B)) :
    (1-η)*h≤w*f S := by
  have sub : S\(S\B)⊆B := by
    intro x hx
    by_contra no
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,no⟩)
  have part := (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => mul_nonneg
    (by norm_num : (0:ℝ)≤2) (pos j))).trans load
  have loss := loss_along_subset mono pos (n:=S.card)
    (fun A _ i hi => conditional_loss nonneg mono pos near remote A i hi)
    (T:=S\B) (S:=S) sdiff_subset le_rfl
  have bd := mul_le_mul_of_nonneg_right part (nonneg (S\B))
  have retained : (1-η)*f (S\B)≤f S := by linarith only [loss,bd]
  calc
    _≤(1-η)*(w*f (S\B)) := mul_le_mul_of_nonneg_left hit (sub_nonneg.mpr eta.le)
    _=w*((1-η)*f (S\B)) := by ring
    _≤_ := mul_le_mul_of_nonneg_left retained wh

#print axioms loss_along_subset
#print axioms conditional_loss
#print axioms transfer_remote_count
end
end Erdos722.ResilientOrbits
