import Mathlib.Data.List.Pairwise
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! Small factor blocks may be merged until every remaining pair exceeds the capacity, preserving all original prime-power divisibilities. -/
namespace Arxiv.«2501.03234».ThetaFactorListMerge

def refines (l blocks : List ℕ) : Prop := ∀ p∈l,∃ b∈blocks,p∣b

lemma step (H : ℕ) (l : List ℕ) (pos : ∀ d∈l,0<d ∧ d≤H) (bad : ¬l.Pairwise fun a b => H<a*b) :
    ∃ u : List ℕ,u.length<l.length ∧ u.prod=l.prod ∧ (∀ d∈u,0<d ∧ d≤H) ∧ refines l u := by
  induction l with
  | nil => exact (bad List.Pairwise.nil).elim
  | cons a t ih =>
    by_cases tail : t.Pairwise fun x y => H<x*y
    · have ex : ∃ b∈t,a*b≤H := by
        by_contra! n
        exact bad (List.pairwise_cons.mpr ⟨n,tail⟩)
      obtain ⟨b,mb,small⟩ := ex
      obtain ⟨v,w,rfl⟩ := List.append_of_mem mb
      let u := (a*b)::(v++w)
      refine ⟨u,by simp [u],by simp [u,List.prod_append];ring,?_,?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl|m
        · exact ⟨Nat.mul_pos (pos a (by simp)).1 (pos b (by simp)).1,small⟩
        · apply pos
          rcases List.mem_append.mp m with mv|mw
          · simp [mv]
          · simp [mw]
      · intro d hd
        rcases List.mem_cons.mp hd with rfl|m
        · exact ⟨_,List.mem_cons_self,dvd_mul_right _ _⟩
        rcases List.mem_append.mp m with mv|mbw
        · exact ⟨d,List.mem_cons_of_mem _ (List.mem_append_left _ mv),dvd_refl _⟩
        rcases List.mem_cons.mp mbw with rfl|mw
        · exact ⟨_,List.mem_cons_self,dvd_mul_left _ _⟩
        · exact ⟨d,List.mem_cons_of_mem _ (List.mem_append_right _ mw),dvd_refl _⟩
    · obtain ⟨v,size,prod,ok,refs⟩ := ih (fun d m => pos d (List.mem_cons_of_mem _ m)) tail
      refine ⟨a::v,by simpa using size,by simp [prod],?_,?_⟩
      · intro d m
        rcases List.mem_cons.mp m with rfl|m
        · exact pos _ List.mem_cons_self
        · exact ok _ m
      · intro d m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨_,List.mem_cons_self,dvd_refl _⟩
        obtain ⟨b,mb,dv⟩ := refs d m
        exact ⟨b,List.mem_cons_of_mem _ mb,dv⟩

theorem close (H : ℕ) (l : List ℕ) (pos : ∀ d∈l,0<d ∧ d≤H) :
    ∃ u : List ℕ,u.Pairwise (fun a b => H<a*b) ∧ u.prod=l.prod ∧ (∀ d∈u,0<d ∧ d≤H) ∧ refines l u := by
  by_cases pair : l.Pairwise fun a b => H<a*b
  · exact ⟨l,pair,rfl,pos,fun p m => ⟨p,m,dvd_refl _⟩⟩
  obtain ⟨v,lt,prod,ok,refs⟩ := step H l pos pair
  obtain ⟨u,hu,pu,ou,ru⟩ := close H v ok
  refine ⟨u,hu,pu.trans prod,ou,?_⟩
  intro p mp
  obtain ⟨a,ma,da⟩ := refs p mp
  obtain ⟨b,mb,db⟩ := ru a ma
  exact ⟨b,mb,da.trans db⟩
termination_by l.length

end Arxiv.«2501.03234».ThetaFactorListMerge
#print axioms Arxiv.«2501.03234».ThetaFactorListMerge.close
