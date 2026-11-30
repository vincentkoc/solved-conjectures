import Green39ForcedBernoulliSampling
import Green39IndependentHitting

/-! # The first vacant site in an output block under Bernoulli sampling -/

open Finset Green39WeightedSubsetAverage Green39ForcedBernoulliSampling Green39IndependentHitting
open scoped Classical Pointwise

namespace Green39CoveredBlockEntrance

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem specified {s q : ℝ} (norm : s+q=1) (D : Finset X) (a : X) (outside : a∉D) :
    avg s q univ (fun A => mark (a∈A ∧ Disjoint A D)) = s*q^D.card := by
  have decomp (A : Finset X) : mark (a∈A ∧ Disjoint A D) + mark (Disjoint A (insert a D)) =
      mark (Disjoint A D) := by
    by_cases ha : a∈A <;> by_cases hd : Disjoint A D <;> simp [mark,ha,hd]
  have pair : avg s q univ (fun A => mark (a∈A ∧ Disjoint A D)) +
      avg s q univ (fun A => mark (Disjoint A (insert a D))) =
      avg s q univ (fun A => mark (Disjoint A D)) := by
    unfold avg
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro A _
    rw [←mul_add,decomp]
  rw [avoid norm,avoid norm] at pair
  simp only [univ_inter,card_insert_of_notMem outside,pow_succ] at pair
  have id := congrArg (· * q^D.card) norm
  linarith only [pair,id]

omit [DecidableEq X] in
theorem avg_sum {K : Type*} (s q : ℝ) (D : Finset K) (f : K → Finset X → ℝ) :
    avg s q univ (fun A => ∑ i∈D, f i A) = ∑ i∈D, avg s q univ (f i) := by
  unfold avg
  simp_rw [mul_sum]
  rw [sum_comm]

variable {p : ℕ}

noncomputable def fibre (U : Finset (ZMod p)) (x : ZMod p) := U.image (fun u => x-u)

theorem fibre_card (U : Finset (ZMod p)) (x : ZMod p) : (fibre U x).card=U.card := by
  apply card_image_of_injective
  exact sub_right_injective

theorem vacancy (A U : Finset (ZMod p)) (x : ZMod p) :
    x∉A+U ↔ Disjoint A (fibre U x) := by
  rw [disjoint_left]
  constructor
  · rintro hx a ha hb
    obtain ⟨u,hu,e⟩ := mem_image.mp hb
    exact hx (mem_add.mpr ⟨a,ha,u,hu,by linear_combination -e⟩)
  · intro hd h
    obtain ⟨a,ha,u,hu,e⟩ := mem_add.mp h
    exact hd ha (mem_image.mpr ⟨u,hu,by linear_combination -e⟩)

noncomputable def exits (U : Finset (ZMod p)) := U.filter (fun u => u+1∉U)

theorem exit_out {U : Finset (ZMod p)} {u : ZMod p} (hu : u∈exits U) (x : ZMod p) :
    x-1-u ∉ fibre U x := by
  rintro h
  obtain ⟨v,hv,e⟩ := mem_image.mp h
  have : v=u+1 := by linear_combination -e
  exact (mem_filter.mp hu).2 (this ▸ hv)

theorem entrance (A U : Finset (ZMod p)) {x : ZMod p} (last : x-1∈A+U) (vac : x∉A+U) :
    ∃ u∈exits U, x-1-u∈A ∧ Disjoint A (fibre U x) := by
  obtain ⟨a,ha,u,hu,e⟩ := mem_add.mp last
  have xeq : a+(u+1)=x := by linear_combination e
  refine ⟨u,mem_filter.mpr ⟨hu,fun bad => vac (mem_add.mpr ⟨a,ha,_,bad,xeq⟩)⟩,?_,(vacancy ..).mp vac⟩
  rwa [show x-1-u=a by linear_combination -e]

/-- Follow the block only until the first vacancy. Either the initial point
was vacant, or this vacancy has an occupied witness at a template exit. -/
theorem first_vacancy (A U : Finset (ZMod p)) (x : ZMod p) (l : ℕ)
    (bad : ∃ j<l,x+(j:ZMod p)∉A+U) :
    Disjoint A (fibre U x) ∨ ∃ j<l, ∃ u∈exits U,
      x+(j:ZMod p)-1-u∈A ∧ Disjoint A (fibre U (x+j)) := by
  classical
  let t := Nat.find bad
  have ht : t<l ∧ x+(t:ZMod p)∉A+U := Nat.find_spec bad
  cases eq : t with
  | zero => exact Or.inl ((vacancy ..).mp (by simpa [eq] using ht.2))
  | succ j =>
    have hj : j<t := by omega
    have prior := Nat.find_min bad (m:=j) hj
    have hit : x+(j:ZMod p)∈A+U := by by_contra han; exact prior ⟨by omega,han⟩
    have pred : x+(t:ZMod p)-1∈A+U := by simpa [eq,←add_assoc] using hit
    exact Or.inr ⟨t,ht.1,entrance A U pred ht.2⟩


/-- Vacancy anywhere in a block costs at most one initial vacancy plus the
expected number of transitions from occupied to vacant sites. -/
theorem probability [NeZero p] {s q : ℝ} (norm : s+q=1) (sp : 0 ≤ s) (qp : 0 ≤ q)
    (U : Finset (ZMod p)) (x : ZMod p) (l : ℕ) :
    avg s q univ (fun A => mark (∃ j<l, x+(j:ZMod p)∉A+U)) ≤
      q^U.card*(1+(l:ℝ)*s*(exits U).card) := by
  classical
  let D := (range l) ×ˢ (exits U)
  let P := fun (i : ℕ × ZMod p) (A : Finset (ZMod p)) =>
    x+(i.1:ZMod p)-1-i.2∈A ∧ Disjoint A (fibre U (x+i.1))
  let B := fun A : Finset (ZMod p) => Disjoint A (fibre U x)
  have bound (A : Finset (ZMod p)) : mark (∃ j<l,x+(j:ZMod p)∉A+U) ≤
      mark (B A) + ∑ i∈D,mark (P i A) := by
    have nn := sum_nonneg (s:=D) fun i _ => nonneg_mark (P i A)
    by_cases failure : ∃ j<l,x+(j:ZMod p)∉A+U
    · rcases first_vacancy A U x l failure with init | ⟨j,hj,u,hu,qual⟩
      · simp [mark,failure,show B A from init]
      · have mem : (j,u)∈D := mem_product.mpr ⟨mem_range.mpr hj,hu⟩
        have entry : P (j,u) A := qual
        have le := single_le_sum (fun i (_ : i∈D) => nonneg_mark (P i A)) mem
        have lower := nonneg_mark (B A)
        rw [show mark (∃ j<l,x+(j:ZMod p)∉A+U)=1 by simp [mark,failure]]
        rw [show mark (P (j,u) A)=1 by simp [mark,entry]] at le
        linarith
    · simp only [mark,if_neg failure]
      exact add_nonneg (nonneg_mark _) nn
  have le := avg_mono sp qp univ (fun A _ => bound A)
  have sep := linear s q 1 1 univ (fun A => mark (B A)) (fun A => ∑ i∈D,mark (P i A))
  simp only [one_mul] at sep
  rw [sep,avg_sum] at le
  have first : avg s q univ (fun A => mark (B A))=q^U.card := by
    simpa only [B,univ_inter,fibre_card] using avoid norm (univ : Finset (ZMod p)) (fibre U x)
  rw [first] at le
  have sum : (∑ i∈D, avg s q univ (fun A => mark (P i A))) = D.card*(s*q^U.card) := by
    apply Eq.trans (sum_congr rfl (g:=fun _ => s*q^U.card) ?_)
    · simp [nsmul_eq_mul]
    · intro i hi
      have hu := (mem_product.mp hi).2
      simpa only [P,fibre_card] using specified norm (fibre U (x+i.1))
        (x+i.1-1-i.2) (exit_out hu (x+i.1))
  rw [sum] at le
  apply le.trans_eq
  simp only [D,card_product,card_range,Nat.cast_mul]
  ring

#print axioms probability

#print axioms specified
#print axioms entrance
#print axioms first_vacancy

end Green39CoveredBlockEntrance
