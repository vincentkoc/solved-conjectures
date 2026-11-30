import CunninghamJonesCriticalFibres

/-! At a simple isolated critical point, the rest of the geometric fibre is simple. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem regular_sheets {p : K[X]} (hd : 0<p.natDegree) {c : K}
    (simple : p.derivative.derivative.eval c≠0)
    (isolate : ∀ x, p.eval x=p.eval c → p.derivative.eval x=0 → x=c) :
    ∃ S : Finset K, p.natDegree≤S.card+2 ∧ ∀ x∈S, p.eval x=p.eval c ∧ p.derivative.eval x≠0 := by
  classical
  let f := p-C (p.eval c)
  have deg : f.natDegree=p.natDegree := natDegree_sub_C
  have fn : f≠0 := fun h => by rw [h,natDegree_zero] at deg;omega
  let s := f.roots.filter (fun x => x≠c)
  have ct : f.roots.count c ≤2 := by
    rw [count_roots]
    by_contra! h
    have e := isRoot_iterate_derivative_of_lt_rootMultiplicity h
    exact simple (by simpa [f,IsRoot,Function.iterate_succ_apply] using e)
  have reg (x : K) (hx : x∈s) : p.eval x=p.eval c ∧ p.derivative.eval x≠0 := by
    obtain ⟨r,ne⟩ := Multiset.mem_filter.mp hx
    have atx : p.eval x=p.eval c := sub_eq_zero.mp (by simpa [f,IsRoot] using (mem_roots fn).mp r)
    exact ⟨atx,fun h => ne (isolate x atx h)⟩
  have nd : s.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    by_cases hx : x∈s
    · have h := reg x hx
      by_contra! dup
      have many : 1 < f.rootMultiplicity x := by
        rw [←count_roots]
        exact dup.trans_le (Multiset.count_le_of_le x (Multiset.filter_le _ _))
      have ex := ((one_lt_rootMultiplicity_iff_isRoot fn).mp many).2
      exact h.2 (by simpa [f,IsRoot] using ex)
    · simp [Multiset.count_eq_zero.mpr hx]
  refine ⟨s.toFinset,?_,fun x hx => reg x (Multiset.mem_toFinset.mp hx)⟩
  rw [Multiset.toFinset_card_of_nodup nd,←deg,(IsAlgClosed.splits f).natDegree_eq_card_roots]
  have parts : Multiset.replicate (f.roots.count c) c+s=f.roots := by
    calc
      _ = f.roots.filter (·=c)+s := congrArg (·+s) (Multiset.filter_eq' f.roots c).symm
      _ = _ := Multiset.filter_add_not _ _
  have card := congrArg Multiset.card parts
  simp only [Multiset.card_add,Multiset.card_replicate] at card
  omega

#print axioms regular_sheets
end
end CunninghamChain.JonesMonodromy
