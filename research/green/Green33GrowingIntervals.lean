import Green33OuterAnnulusCounts
/-! Operations on window counts with an explicit scale for the allowed deficit. -/
namespace Green33UniformSizeWindows
open Finset
open scoped Classical

noncomputable def intervalScale (b V:ℕ):ℝ:=min (Real.sqrt V) (outerShape b V)
theorem scale_pos (b V:ℕ) (v:0<V) : 1 ≤ intervalScale b V :=
  le_min (Real.one_le_sqrt.mpr (by exact_mod_cast v)) (one_le_outer b V)

/-- A single constant works for all deficit bounds H and both interval scales. -/
def GrowingWindows (P:ℕ→ℕ→Prop):Prop:=∃ C:ℝ,0≤C ∧ ∀ H b V:ℕ,0<V →
    (windowCount (P H) b V:ℝ)≤C*(H+1)*intervalScale b V

theorem sum_window_bound {ι:Type*} (S:Finset ι) (P:ι→ℕ→Prop) (b V:ℕ) :
    windowCount (fun k=>∃ i∈S,P i k) b V≤∑ i∈S,windowCount (P i) b V := by
  let A (i:ι):=(range V).filter fun j=>P i (b+j)
  have sub:(range V).filter (fun j=>∃ i∈S,P i (b+j)) ⊆ S.biUnion A := by
    intro j hj
    obtain ⟨idx,i,hi,w⟩:=mem_filter.mp hj
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨idx,w⟩⟩
  calc
    _ = ((range V).filter (fun j=>∃ i∈S,P i (b+j))).card := by unfold windowCount;congr 1;ext i;simp
    _ ≤ ∑ i∈S,(A i).card := (card_le_card sub).trans (card_biUnion_le ..)
    _ = _ := by apply sum_congr rfl;intro i _;rfl

theorem GrowingWindows.mono {P Q:ℕ→ℕ→Prop} (big:GrowingWindows P) (sub:∀ H k,Q H k → P H k) :
    GrowingWindows Q := by
  obtain ⟨C,cn,fit⟩:=big
  refine ⟨C,cn,fun H b V vp=>(le_trans ?_ (fit H b V vp))⟩
  have h:windowCount (Q H) b V≤windowCount (P H) b V := by
    apply card_le_card
    intro i hi;exact mem_filter.mpr ⟨(mem_filter.mp hi).1,sub _ _ (mem_filter.mp hi).2⟩
  exact_mod_cast h

theorem GrowingWindows.finite_union {ι:Type*} (S:Finset ι) (P:ι→ℕ→ℕ→Prop)
    (each:∀ i∈S,GrowingWindows (P i)) : GrowingWindows (fun H k=>∃ i∈S,P i H k) := by
  choose D dn fit using each
  let C (i:ι):ℝ:=if hi:i∈S then D i hi else 0
  refine ⟨∑ i∈S,C i,sum_nonneg (fun i hi=>by simpa only [C,dif_pos hi] using dn i hi),fun H b V vp=>?_⟩
  have inc: (windowCount (fun k=>∃ i∈S,P i H k) b V:ℝ) ≤ ∑ i∈S,(windowCount (P i H) b V:ℝ) := by
    exact_mod_cast sum_window_bound S (fun i=>P i H) b V
  apply inc.trans
  simp only [sum_mul]
  exact sum_le_sum (fun i hi=>by simpa only [C,dif_pos hi] using fit i hi H b V vp)

theorem growing_union {P Q:ℕ→ℕ→Prop} (hp:GrowingWindows P) (hq:GrowingWindows Q) :
    GrowingWindows (fun H k=>P H k ∨ Q H k) := by
  let E (x:Bool):ℕ→ℕ→Prop:=if x then P else Q
  have all:=GrowingWindows.finite_union univ E (fun i _=>by cases i <;> simp [E,hp,hq])
  apply all.mono
  intro H k h
  rcases h with yes|yes
  · exact ⟨true,mem_univ _,by simpa [E] using yes⟩
  · exact ⟨false,mem_univ _,by simpa [E] using yes⟩

/-- The part below the quadratic cutoff also satisfies the same two scales. -/
theorem growing_initial (L:ℕ):GrowingWindows (fun H k=>k<L*(H+1)^2) := by
  refine ⟨L+1,by positivity,fun H b V vp=>?_⟩
  let X:=(range V).filter (fun i=>b+i<L*(H+1)^2)
  have eq:windowCount (fun k=>k<L*(H+1)^2) b V=X.card:=by unfold X windowCount;congr 1;ext i;simp
  rw [eq]
  change (X.card:ℝ)≤((L:ℝ)+1)*(H+1)*min (Real.sqrt V) (outerShape b V)
  have small:X.card≤L*(H+1)^2:=by
    have sub:X⊆range (L*(H+1)^2):=fun i hi=>mem_range.mpr (by have: b+i<L*(H+1)^2 := (mem_filter.mp hi).2;omega)
    exact (card_le_card sub).trans_eq (card_range _)
  have short:X.card≤V:=(card_filter_le ..).trans_eq (card_range _)
  have a:(X.card:ℝ)≤(L:ℝ)*(H+1)^2:=by exact_mod_cast small
  have v:(X.card:ℝ)≤V:=by exact_mod_cast short
  rw [mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have prod:=mul_le_mul a v (Nat.cast_nonneg (α:=ℝ) X.card) (by positivity)
    have up:(L:ℝ)≤(L+1)^2:=by nlinarith [sq_nonneg (L:ℝ),Nat.cast_nonneg (α:=ℝ) L]
    nlinarith only [prod,mul_le_mul_of_nonneg_right up (show 0≤((H:ℝ)+1)^2*V by positivity)]
  · by_cases empty:X=∅
    · simp only [empty,card_empty,Nat.cast_zero];exact mul_nonneg (by positivity) ((by norm_num : (0:ℝ)≤1).trans (one_le_outer b V))
    obtain ⟨j,hj⟩:=nonempty_iff_ne_empty.mpr empty
    have bsmall:b+1≤L*(H+1)^2:=by have : b+j<L*(H+1)^2 :=(mem_filter.mp hj).2;omega
    have br:(b:ℝ)+1≤(L:ℝ)*(H+1)^2:=by exact_mod_cast bsmall
    have rad:Real.sqrt ((b:ℝ)+1)≤((L:ℝ)+1)*(H+1):=by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity),mul_pow]
      have up:(L:ℝ)≤(L+1)^2:=by nlinarith [sq_nonneg (L:ℝ),Nat.cast_nonneg (α:=ℝ) L]
      exact br.trans (mul_le_mul_of_nonneg_right up (sq_nonneg _))
    have rp:0<Real.sqrt ((b:ℝ)+1):=Real.sqrt_pos.mpr (by positivity)
    have cb:=mul_le_mul_of_nonneg_right rad (div_nonneg (Nat.cast_nonneg (α:=ℝ) V) rp.le)
    rw [show Real.sqrt ((b:ℝ)+1)*(V/Real.sqrt ((b:ℝ)+1))=(V:ℝ) by field_simp] at cb
    unfold outerShape
    nlinarith only [cb,v,mul_nonneg (show 0≤(L:ℝ)+1 by positivity) (show 0≤(H:ℝ)+1 by positivity)]

#print axioms growing_initial
end Green33UniformSizeWindows
