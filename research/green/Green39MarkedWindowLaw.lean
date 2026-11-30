import Green39PoissonZeroCoupling
import Green39GapInfluences

/-! # A finite Poisson estimate for any family of marked empty windows -/

open Finset Green39WeightedSubsetAverage Green39ForcedBernoulliSampling Green39GapConditioning
open Green39IndependentHitting Green39GapInfluences Real
open scoped Classical

namespace Green39MarkedWindowLaw

variable {X I : Type*} [Fintype X] [DecidableEq X] [DecidableEq I]

noncomputable def marks (S : Finset I) (site : I → X) (B : I → Finset X) (A : Finset X) : Finset I :=
  S.filter fun i => occurs (site i) (B i) A

private theorem mismatch (S E F : Finset I) (i : I) (eS : E⊆S) (fS : F⊆S) (hit : i∈F) :
    mark (E.card≠F.card-1) ≤ mark (i∈E) + ∑ j∈S.erase i,mark (¬(j∈E ↔ j∈F)) := by
  have pos : 0≤∑ j∈S.erase i,mark (¬(j∈E ↔ j∈F)) := sum_nonneg fun _ _ => nonneg_mark _
  by_cases same : E.card=F.card-1
  · simp only [same,ne_eq,not_true_eq_false,mark,if_false];exact add_nonneg (by positivity) pos
  by_cases ih : i∈E
  · simpa [mark,same,ih] using pos
  have neq : E≠F.erase i := fun eq => same (eq ▸ card_erase_of_mem hit)
  obtain ⟨j,flip⟩ : ∃ j, ¬(j∈E ↔ j∈F.erase i) := by by_contra! h;exact neq (Finset.ext h)
  have diff : j≠i := by rintro rfl;simp [ih] at flip
  have sep : ¬(j∈E ↔ j∈F) := by simpa [mem_erase,diff] using flip
  have inS : j∈S := by
    by_contra! out
    exact sep (iff_of_false (fun h => out (eS h)) (fun h => out (fS h)))
  have single := single_le_sum (s:=S.erase i) (f:=fun t => mark (¬(t∈E ↔ t∈F)))
    (fun _ _ => nonneg_mark _) (mem_erase.mpr ⟨diff,inS⟩)
  simpa only [mark,if_pos same,if_pos sep,if_neg ih,zero_add] using single

theorem bound (S : Finset I) (site : I → X) (B : I → Finset X)
    (away : ∀ i∈S,site i∉B i) {p q : ℝ} (norm : p+q=1) (pp : 0≤p) (qq : 0≤q) :
    let h := fun i => p*q^(B i).card
    |avg p q univ (fun A => mark (marks S site B A=∅))-exp (-(∑ i∈S,h i))| ≤
      ∑ i∈S,h i*(h i+∑ j∈S.erase i,changeProb p q (site i) (B i) (site j) (B j)) := by
  intro h
  let E := marks S site B
  let T := (univ : Finset X).powerset
  let w (A : Finset X) := p^A.card*q^((univ : Finset X).card-A.card)
  let F (i) := force (site i) (B i)
  have pn (i) (_ : i∈S) : 0≤h i := by dsimp [h];positivity
  have wn (A) (_ : A∈T) : 0≤w A := by dsimp [w];positivity
  have total : ∑ A∈T,w A=1 := by simpa [avg,w,T] using constant norm (univ : Finset X) 1
  have mem (i) (A) : i∈E A ↔ i∈S ∧ occurs (site i) (B i) A := mem_filter
  have sub (A) : E A⊆S := filter_subset ..
  have cond (i) (hi : i∈S) (f : Finset X → ℝ) :
      (∑ A∈T,w A*(if i∈E A then f A else 0))=h i*(∑ A∈T,w A*f (F i A)) := by
    simpa only [mem,hi,true_and] using (show
      (∑ A∈T,w A*(if occurs (site i) (B i) A then f A else 0))=h i*(∑ A∈T,w A*f (F i A))
      from law norm (site i) _ (away i hi) f)
  have b := Green39PoissonZeroCoupling.estimate T S w h E F wn pn total (fun A _ => sub A) cond
  have ident (A) : (if (E A).card=0 then (1:ℝ) else 0)=mark (E A=∅) := by simp [mark]
  simp only [ident] at b
  apply b.trans
  apply sum_le_sum;intro i hi
  apply mul_le_mul_of_nonneg_left _ (pn i hi)
  have forced (A) : i∈E (F i A) := mem_filter.mpr ⟨hi,mem_insert_self ..,
    Finset.disjoint_insert_left.mpr ⟨away i hi,disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2⟩⟩
  have one (A) : mark ((E A).card≠(E (F i A)).card-1) ≤
      mark (occurs (site i) (B i) A)+∑ j∈S.erase i, mark (¬(occurs (site j) (B j) A ↔ occurs (site j) (B j) (F i A))) := by
    have cmp := mismatch S (E A) (E (F i A)) i (sub _) (sub _) (forced A)
    apply cmp.trans_eq
    congr 1
    · simp only [mem,hi,true_and]
    · apply sum_congr rfl;intro j hj
      simp only [mem,(mem_erase.mp hj).2,true_and]
  have avg1 := avg_mono pp qq (univ : Finset X) (fun A _ => one A)
  have lhs (A) : (if (E A).card=(E (F i A)).card-1 then (0:ℝ) else 1)=mark ((E A).card≠(E (F i A)).card-1) := by
    unfold mark;split <;> simp_all
  simp_rw [lhs]
  refine avg1.trans_eq ?_
  change (∑ A∈T,w A*(_+_))=_
  simp_rw [mul_add,sum_add_distrib,mul_sum]
  rw [sum_comm (s:=T) (t:=S.erase i)]
  exact congrArg (· + ∑ j∈S.erase i,changeProb p q (site i) (B i) (site j) (B j))
    (probability norm _ _ (away i hi))

#print axioms bound

end Green39MarkedWindowLaw
