import HosoyaProgressionFixedCounts

/-! How often do selected prime-step progression forms all lack a projective root? -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Finset Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section
variable {q : ℕ} [Fact q.Prime]

def offsetsEmpty (S : Finset (ZMod q)) (v : S → ℕ) : ℝ := if ∀ r, v r=0 then 1 else 0

theorem offset_empty_iff (M : Motion q) (r : ZMod q) :
    M.offsetFixed r.val=0 ↔ M.slope=1 ∧ r*M.source≠M.target := by
  simp only [Motion.offsetFixed,card_eq_zero,filter_eq_empty_iff,mem_univ,true_implies,Motion.offsetIndex,ZMod.natCast_zmod_val]
  by_cases h : M.slope=1
  · simp [h,sub_eq_zero]
  · have ne : 1-M.slope.val≠0 := sub_ne_zero.mpr (fun eq => h (Units.ext eq.symm))
    have ex : ∃ i : ZMod q, r*M.source-M.target+M.slope.val*i=i := by
      refine ⟨(r*M.source-M.target)/(1-M.slope.val),?_⟩
      field_simp
      ring
    simp [h,ex]

private theorem number_of_targets (S : Finset (ZMod q)) (pos : S.Nonempty) (x : ZMod q) :
    (∑ y : ZMod q, if ∀ r∈S, r*x≠y then (1:ℝ) else 0)=
      if x=0 then ((q-1:ℕ):ℝ) else ((q-S.card:ℕ):ℝ) := by
  let B := S.image (·*x)
  have filtered : univ.filter (fun y => ∀ r∈S, r*x≠y)=univ\B := by
    ext y
    simp [B,not_exists,not_and]
  rw [←sum_filter,filtered,sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
  by_cases h : x=0
  · have singleton : B={0} := by
      obtain ⟨z,hz⟩ := pos
      ext y
      constructor
      · rintro hy
        obtain ⟨w,_,eq⟩ := mem_image.mp hy
        simpa [h] using eq.symm
      · intro hy
        exact mem_image.mpr ⟨z,hz,by simpa [h] using (mem_singleton.mp hy).symm⟩
    simp [h,singleton]
  · rw [if_neg h,card_image_of_injective _ (fun u v eq => mul_right_cancel₀ h eq)]

theorem offset_empty_law (S : Finset (ZMod q)) (pos : S.Nonempty) :
    uniform (Motion q) (fun M => offsetsEmpty S (fun j => M.offsetFixed j.val.val))=
      ((q:ℝ)+1-S.card)/(q:ℝ)^2 := by
  let w := fun z : (ZMod q)ˣ × ZMod q × ZMod q =>
    if z.1=1 ∧ ∀ r∈S, r*z.2.1≠z.2.2 then (1:ℝ) else 0
  have rewrite_weight (M : Motion q) : offsetsEmpty S (fun j => M.offsetFixed j.val.val)=w (Motion.coordinates M) := by
    unfold offsetsEmpty w
    congr 1
    apply propext
    change (∀ j : S, M.offsetFixed j.val.val=0) ↔ _
    simp_rw [offset_empty_iff]
    change (∀ j : S, M.slope=1 ∧ j.val*M.source≠M.target) ↔ M.slope=1 ∧ ∀ z∈S, z*M.source≠M.target
    obtain ⟨z,hz⟩ := pos
    constructor
    · exact fun h => ⟨(h ⟨z,hz⟩).1,fun z hz => (h ⟨z,hz⟩).2⟩
    · exact fun h j => ⟨h.1,h.2 _ j.property⟩
  have total : (∑ M : Motion q, offsetsEmpty S (fun j => M.offsetFixed j.val.val))=∑ z,w z := by
    simp_rw [rewrite_weight]
    exact Equiv.sum_comp Motion.coordinates w
  have inner (a : (ZMod q)ˣ) (x : ZMod q) :
      (∑ y : ZMod q, w (a,x,y))= if a=1 then (if x=0 then ((q-1:ℕ):ℝ) else ((q-S.card:ℕ):ℝ)) else 0 := by
    by_cases h : a=1
    · simpa [w,h] using number_of_targets S pos x
    · simp [w,h]
  change (∑ M : Motion q, offsetsEmpty S (fun j => M.offsetFixed j.val.val))/Fintype.card (Motion q)=_
  rw [total,Fintype.card_congr Motion.coordinates,Fintype.card_prod,Fintype.card_prod,
    ZMod.card_units_eq_totient,ZMod.card,Nat.totient_prime (Fact.out : q.Prime),Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type,inner]
  simp only [sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,if_true]
  have slice : (∑ x : ZMod q, if x=0 then ((q-1:ℕ):ℝ) else ((q-S.card:ℕ):ℝ))=
      ((q-1:ℕ):ℝ)+((q-1:ℕ):ℝ)*((q-S.card:ℕ):ℝ) := by
    rw [sum_ite]
    have h0 : (univ.filter (fun x : ZMod q => x=0))={0} := by ext j;simp
    simp [h0,Finset.filter_ne',ZMod.card]
  rw [slice]
  have le : S.card≤q := by simpa using card_le_univ S
  push_cast [Nat.cast_sub (Fact.out : q.Prime).one_le,Nat.cast_sub le]
  have nz : (q:ℝ)-1≠0 := by
    have h : (1:ℝ)<(q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).one_lt
    linarith
  field_simp
  ring

#print axioms offset_empty_law
end
end Arxiv.«2211.10788».OddHosoyaAction
