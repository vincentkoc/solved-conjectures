import Green39WeightedSubsetAverage

/-! # Conditioning independent binary coordinates on a prescribed pattern -/

open Finset Green39WeightedSubsetAverage
open scoped Classical

namespace Green39ForcedBernoulliSampling

variable {X : Type*} [DecidableEq X]

omit [DecidableEq X] in
theorem congr_avg (p q : ℝ) (S : Finset X) {f g : Finset X → ℝ}
    (eq : ∀ A⊆S, f A=g A) : avg p q S f=avg p q S g := by
  unfold avg;apply sum_congr rfl
  intro A ha;rw [eq A (mem_powerset.mp ha)]

omit [DecidableEq X] in
theorem linear (p q a b : ℝ) (S : Finset X) (f g : Finset X → ℝ) :
    avg p q S (fun A => a*f A+b*g A) = a*avg p q S f+b*avg p q S g := by
  unfold avg;rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro A _;ring

theorem constant {p q : ℝ} (norm : p+q=1) (S : Finset X) (c : ℝ) :
    avg p q S (fun _ => c)=c := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S out ih => simpa only [avg_insert p q out,←add_mul,add_comm q p,norm,one_mul] using ih

theorem split (p q : ℝ) (W R : Finset X) (sep : Disjoint W R) (f : Finset X → ℝ) :
    avg p q (W∪R) f=avg p q W (fun U => avg p q R (fun V => f (U∪V))) := by
  induction W using Finset.induction_on generalizing f with
  | empty => simp
  | insert x W out ih =>
    obtain ⟨miss,rest⟩ := Finset.disjoint_insert_left.mp sep
    have absent : x∉W∪R := fun h => (mem_union.mp h).elim out miss
    rw [insert_union,avg_insert p q absent,ih rest,avg_insert p q out]
    apply congr_avg
    intro A _
    simpa only [insert_union] using linear p q q p R (fun V => f (A∪V)) (fun V => f (insert x (A∪V)))

/-- The law after fixing the coordinates in W to C is obtained by overwriting W in a fresh draw. -/
theorem overwrite {p q : ℝ} (norm : p+q=1) (W R C : Finset X) (sep : Disjoint W R)
    (sub : C⊆W) (f : Finset X → ℝ) :
    avg p q (W∪R) (fun A => if A∩W=C then f A else 0) =
      (p^C.card*q^(W.card-C.card))*avg p q (W∪R) (fun A => f (C∪(A\W))) := by
  have part (U V : Finset X) (su : U⊆W) (sv : V⊆R) :
      (U∪V)∩W=U ∧ (U∪V)\W=V := by
    have dis := sep.mono_right sv
    constructor <;> ext x
    · simp only [mem_inter,mem_union]
      constructor
      · rintro ⟨h,xw⟩;exact h.resolve_right (fun hv => disjoint_left.mp dis xw hv)
      · exact fun xu => ⟨Or.inl xu,su xu⟩
    · simp only [mem_sdiff,mem_union]
      constructor
      · rintro ⟨h,nw⟩;exact h.resolve_left (fun xu => nw (su xu))
      · exact fun hv => ⟨Or.inr hv,fun hw => disjoint_left.mp dis hw hv⟩
  let value := avg p q R (fun V => f (C∪V))
  have left : avg p q (W∪R) (fun A => if A∩W=C then f A else 0) =
      avg p q W (fun U => if U=C then value else 0) := by
    rw [split p q W R sep]
    apply congr_avg;intro U su
    by_cases eq : U=C
    · subst U;rw [if_pos rfl]
      exact congr_avg p q R fun V sv => if_pos (part C V sub sv).1
    · rw [if_neg eq]
      refine (congr_avg p q R (g:=fun _ => 0) ?_).trans (constant norm R 0)
      exact fun V sv => if_neg (fun h => eq ((part U V su sv).1.symm.trans h))
  have right : avg p q (W∪R) (fun A => f (C∪(A\W)))=value := by
    rw [split p q W R sep,←constant norm W value]
    apply congr_avg;intro U su
    exact congr_avg p q R fun V sv => by rw [(part U V su sv).2]
  rw [left,right]
  unfold avg;classical
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_powerset.mpr sub,if_true]

#print axioms split
#print axioms overwrite

end Green39ForcedBernoulliSampling
