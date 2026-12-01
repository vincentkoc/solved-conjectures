import Green51CubicDegreeBudget
import Green51QuadraticShearAttainment
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! # The exact omission spectrum for ordinary cubic graph sumsets -/

open scoped Pointwise

open Finset Polynomial Green51FibreGraphs
open scoped Classical Pointwise

namespace Green51CubicOmissions

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem polynomial_eval (P : K[X]) (deg : P.natDegree ≤ 3) (x : K) :
    P.eval x=cubic (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) x := by
  rw [eval_eq_sum_range' (n := 4) (by omega : P.natDegree < 4)]
  simp [Finset.sum_range_succ,cubic]
  <;> ring

theorem odd_trace {m : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) :
    Algebra.trace F K 1=1 := by
  have s := Algebra.trace_algebraMap (R := F) (S := K) (1:F)
  rw [map_one,dim] at s
  obtain ⟨j,eq⟩ := odd
  rw [s,show m=(j+j)+1 by omega,add_nsmul,add_nsmul,CharTwo.add_self_eq_zero,one_nsmul,zero_add]

private theorem reindex {I J : Type*} (e : I ≃ J) (f : J → K → K) :
    missed (fun i => f (e i))=missed f := by
  classical
  ext p
  obtain ⟨h,v⟩ := p
  rw [mem_missed,mem_missed]
  apply and_congr_right;intro _
  constructor
  · intro h j;simpa using h (e.symm j)
  · intro h i;exact h (e i)

theorem graph_omissions {I : Type*} (f : I → K → K) [DecidableEq K] :
    missed f=univ.filter (fun p : K×K => p.1≠0 ∧
      ∀ i,p ∉ Green51PunctureUnions.graph (f i)+Green51PunctureUnions.graph (f i)) := by
  classical
  ext ⟨h,v⟩
  rw [mem_missed,mem_filter]
  simp only [mem_univ,true_and]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply not_congr
  constructor
  · rintro ⟨x,eq⟩
    exact mem_add.mpr ⟨(x,f i x),mem_image.mpr ⟨x,mem_univ _,rfl⟩,
      (x+h,f i (x+h)),mem_image.mpr ⟨_,mem_univ _,rfl⟩,
      Prod.ext (by change x+(x+h)=h;rw [←add_assoc,CharTwo.add_self_eq_zero,zero_add]) eq⟩
  · intro ins
    obtain ⟨p,hp,s,hs,e⟩ := mem_add.mp ins
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hs
    have eq : x+y=h := congrArg Prod.fst e
    refine ⟨x,?_⟩
    rw [←eq,←add_assoc,CharTwo.add_self_eq_zero,zero_add]
    exact congrArg Prod.snd e

theorem polynomial_minimum {m r : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) (room : r ≤ m) :
    ∃ P : Fin (r+1) → K[X],(∀ i,(P i).natDegree ≤ 3) ∧
      (missed (fun i x => (P i).eval x)).card=(2^(m-r)-1)*2^(m-1) ∧
      ∀ A : Fin (r+1) → K[X],(∀ i,(A i).natDegree ≤ 3) →
        (2^(m-r)-1)*2^(m-1) ≤ (missed (fun i x => (A i).eval x)).card := by
  classical
  have trace := odd_trace dim odd
  obtain ⟨c,hits⟩ := shear_attainment dim room trace
  let e : Fin (r+1) ≃ Option (Fin r) := (Fintype.equivFinOfCardEq (by simp)).symm
  let P (i : Fin (r+1)) : K[X] := X^3+C ((e i).elim 0 c)*X^2
  refine ⟨P,fun i => natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_X_pow_le _ _).trans (by decide)),?_,?_⟩
  · have poly : (fun i x => (P i).eval x)=(fun i => cubic 1 ((e i).elim 0 c) 0 0) := by
      funext i x;simp [P,cubic]
    rw [poly,reindex e (fun i : Option (Fin r) => cubic 1 (i.elim 0 c) 0 0)]
    exact hits
  · intro A deg
    by_cases full : r=m
    · simp [full]
    have hm : 0 < m := by obtain ⟨j,eq⟩ := odd;omega
    have less : r+1 ≤ m := by omega
    have raw := degree_lower (fun i => (A i).coeff 3) (fun i => (A i).coeff 2)
      (fun i => (A i).coeff 1) (fun i => (A i).coeff 0) trace dim (by simp) (by simpa using less)
    have poly : (fun i x => (A i).eval x)=
        (fun i => cubic ((A i).coeff 3) ((A i).coeff 2) ((A i).coeff 1) ((A i).coeff 0)) :=
      funext (fun i => funext (polynomial_eval _ (deg i)))
    rw [←poly,Fintype.card_fin] at raw
    have total : (2^(m-r)-1)*2^(m-1)+2^(m-1)=2^(2*m-(r+1)) := by
      rw [←Nat.add_one_mul,Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) (m-r))),←pow_add]
      congr 1;omega
    omega


theorem cover_threshold {m k : ℕ} (dim : Module.finrank F K=m) (odd : Odd m) :
    (∃ P : Fin k → K[X],(∀ i,(P i).natDegree ≤ 3) ∧
      ∀ h : K,h≠0 → ∀ v : K,∃ i x,(P i).eval x+(P i).eval (x+h)=v) ↔ m+1 ≤ k := by
  classical
  constructor
  · rintro ⟨P,deg,covers⟩
    by_contra! small
    cases k with
    | zero =>
      obtain ⟨i,_⟩ := covers 1 one_ne_zero 0
      exact Fin.elim0 i
    | succ r =>
      have room : r < m := by omega
      obtain ⟨_,_,_,least⟩ := polynomial_minimum dim odd (Nat.le_of_lt room)
      have bound := least P deg
      have em : missed (fun i x => (P i).eval x)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro ⟨h,v⟩ hp
        obtain ⟨hn,none⟩ := (mem_missed _ h v).mp hp
        obtain ⟨i,x,eq⟩ := covers h hn v
        exact none i ⟨x,eq⟩
      rw [em,card_empty] at bound
      have large : 1 < 2^(m-r) := one_lt_pow₀ (by decide) (by omega)
      have pos : 0 < (2^(m-r)-1)*2^(m-1) := Nat.mul_pos (by omega) (by positivity)
      omega
  · intro room
    obtain ⟨P,deg,least,_⟩ := polynomial_minimum dim odd (le_refl m)
    have em : missed (fun i x => (P i).eval x)=∅ := card_eq_zero.mp (by simpa using least)
    let A (i : Fin k) : K[X] := if h : i.val < m+1 then P ⟨i.val,h⟩ else 0
    refine ⟨A,fun i => ?_,fun h hn v => ?_⟩
    · by_cases e : i.val < m+1
      · simpa only [A,dif_pos e] using deg ⟨i.val,e⟩
      · rw [show A i=0 by exact dif_neg e];simp
    · have avail : ∃ i x,(P i).eval x+(P i).eval (x+h)=v := by
        by_contra! none
        have bad := (mem_missed (fun i x => (P i).eval x) h v).mpr
          ⟨hn,fun i ⟨x,eq⟩ => none i x eq⟩
        simpa [em] using bad
      obtain ⟨i,x,eq⟩ := avail
      exact ⟨⟨i.val,lt_of_lt_of_le i.isLt room⟩,x,by simpa only [A,dif_pos i.isLt] using eq⟩

end Green51CubicOmissions

#print axioms Green51CubicOmissions.polynomial_eval
#print axioms Green51CubicOmissions.odd_trace
#print axioms Green51CubicOmissions.graph_omissions
#print axioms Green51CubicOmissions.polynomial_minimum
#print axioms Green51CubicOmissions.cover_threshold
