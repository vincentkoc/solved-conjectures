import CunninghamJonesCriticalFibres

/-! Simple critical points with distinct values exclude polynomial decompositions. -/
namespace CunninghamChain.JonesMonodromy
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

theorem composition_degree_le_one (f u v : K[X]) (he : f=u.comp v)
    (simple : ∀ x, f.derivative.eval x=0 → f.derivative.derivative.eval x≠0)
    (distinct : ∀ x y, f.derivative.eval x=0 → f.derivative.eval y=0 →
      f.eval x=f.eval y → x=y) : u.natDegree≤1 ∨ v.natDegree≤1 := by
  classical
  by_contra! both
  obtain ⟨hu,hv⟩ := both
  have du : u.derivative.degree≠0 := by
    intro e
    have h := u.natDegree_derivative
    rw [natDegree_eq_zero_iff_degree_le_zero.mpr e.le] at h
    omega
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_root u.derivative du
  change u.derivative.eval c=0 at hc
  let p := v-C c
  have dp : p.natDegree=v.natDegree := natDegree_sub_C
  have pn : p≠0 := fun e => by rw [e,natDegree_zero] at dp; omega
  have critical (x : K) (hx : v.eval x=c) : f.derivative.eval x=0 := by
    simp [he,derivative_comp,eval_comp,hx,hc]
  have regular (x : K) (hx : v.eval x=c) : v.derivative.eval x≠0 := by
    intro van
    apply simple x (critical x hx)
    simp [he,derivative_comp,derivative_mul,eval_comp,hx,hc,van]
  have nd : p.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro x
    rw [count_roots]
    by_contra! h
    obtain ⟨pr,dr⟩ := (one_lt_rootMultiplicity_iff_isRoot pn).mp h
    have hx : v.eval x=c := sub_eq_zero.mp (by simpa [p,IsRoot] using pr)
    exact regular x hx (by simpa [p,IsRoot] using dr)
  have one : p.roots.toFinset.card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have vx : v.eval x=c := sub_eq_zero.mp (by simpa [p,IsRoot] using (mem_roots pn).mp (Multiset.mem_toFinset.mp hx))
    have vy : v.eval y=c := sub_eq_zero.mp (by simpa [p,IsRoot] using (mem_roots pn).mp (Multiset.mem_toFinset.mp hy))
    exact distinct x y (critical x vx) (critical y vy) (by simp [he,eval_comp,vx,vy])
  rw [Multiset.toFinset_card_of_nodup nd,← (IsAlgClosed.splits p).natDegree_eq_card_roots,dp] at one
  omega

theorem geom_indecomposable {n : ℕ} (hn : 0<n) (u v : K[X]) (he : geom K n=u.comp v) :
    u.natDegree≤1 ∨ v.natDegree≤1 :=
  composition_degree_le_one _ _ _ he (fun _ => simple_critical (by exact_mod_cast hn.ne') (by exact_mod_cast Nat.succ_ne_zero n))
    (fun _ _ => critical_values_injective (by exact_mod_cast hn.ne') (by exact_mod_cast Nat.succ_ne_zero n))

#print axioms composition_degree_le_one
#print axioms geom_indecomposable
end
end CunninghamChain.JonesMonodromy
