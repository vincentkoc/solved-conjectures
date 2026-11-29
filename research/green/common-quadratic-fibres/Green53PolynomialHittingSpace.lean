import Green53PeriodAverage

/-! # A common hitting space from the sum of the individual degree weights -/

open scoped Pointwise

open Finset Green53PolynomialColours
open scoped Classical
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U ι : Type*} [AddCommGroup U] [Module F U] [Fintype U] [Fintype ι]

theorem period_generators (m : ℕ) (f : ι → U → F) (d : ι → ℕ) (deg : ∀ i,Degree (d i) (f i))
    (hit : ∀ i,∃ x,f i x≠0) (bound : (∑ i,period_weight (f i) (d i)) < 2^m) :
    ∃ S : Finset U,S.card ≤ m ∧ ∀ i x,∃ u∈Submodule.span F (↑S : Set U),f i (x+u)≠0 := by
  classical
  induction m generalizing f d with
  | zero =>
    simp only [pow_zero,Nat.lt_one_iff] at bound
    refine ⟨∅,by simp,fun i x => ⟨0,Submodule.zero_mem _,?_⟩⟩
    have s := single_le_sum (s:=univ) (f:=fun i => period_weight (f i) (d i))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [bound] at s
    have constant : ¬working (f i) := by
      intro active
      obtain ⟨a,ha⟩ := change_exists active
      have pos := period_weight_drop (deg i) ha
      omega
    have same (v : U) : f i v=f i 0 := by by_contra h;exact constant ⟨v,h⟩
    obtain ⟨v,hv⟩ := hit i
    rwa [same (x+0),←same v]
  | succ m ih =>
    obtain ⟨a,small⟩ := common_period_step f d deg
    have hbound : (∑ i,period_weight (step (f i) a) (budget (f i) (d i) a)) < 2^m := by
      rw [pow_succ] at bound
      omega
    obtain ⟨S,sz,shift⟩ := ih (fun i => step (f i) a) (fun i => budget (f i) (d i) a)
      (fun i => step_degree (deg i) a) (fun i => step_hit (hit i) a) hbound
    refine ⟨insert a S,(card_insert_le _ _).trans (Nat.add_le_add_right sz 1),?_⟩
    intro i x
    obtain ⟨u,hu,good⟩ := shift i x
    let T := Submodule.span F (↑(insert a S) : Set U)
    have inT : u ∈ T := Submodule.span_mono (show (S:Set U)⊆↑(insert a S) from fun _ h => mem_insert_of_mem h) hu
    have aT : a ∈ T := Submodule.subset_span (mem_insert_self ..)
    by_cases h : changes (f i) a
    · by_cases orig : f i (x+u)=0
      · refine ⟨u+a,T.add_mem inT aT,?_⟩
        simpa [step,h,fwdDiff,orig,add_assoc] using good
      · exact ⟨u,inT,orig⟩
    · exact ⟨u,inT,by simpa [step,h] using good⟩

theorem degree_subspace (m : ℕ) (f : ι → U → F) (d : ι → ℕ) (deg : ∀ i,Degree (d i) (f i))
    (hit : ∀ i,∃ x,f i x≠0) (bound : (∑ i, (2^(d i)-1)) < 2^m) :
    ∃ T : Submodule F U,Module.finrank F T ≤ m ∧ ∀ i x,∃ u ∈ T,f i (x+u)≠0 := by
  classical
  have le (i : ι) : period_weight (f i) (d i) ≤ 2^(d i)-1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (min_le_left _ _)) 1
  obtain ⟨S,sz,sh⟩ := period_generators m f d deg hit ((sum_le_sum (fun i _ => le i)).trans_lt bound)
  exact ⟨_,(finrank_span_le_card (R:=F) (S:Set U)).trans (by simpa using sz),sh⟩

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.period_generators
#print axioms Green53CommonShiftSpace.degree_subspace
