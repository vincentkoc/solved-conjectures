import HosoyaAffineFactorClearance

/-! At a zero of a rational linear combination of shifts, clear the earlier
denominators once. The final denominator must divide the resulting integer. -/
namespace Arxiv.«2211.10788».HosoyaQuotients
open Finset HosoyaAffineAlgebra

def quotient (A B : List AffineSite) (t : ℕ) : ℚ := (values A t:ℚ)/values B t

def earlier (B : List AffineSite) (D : ℕ) :=
  (List.range D).flatMap fun j => B.map fun u => shifted u j

theorem shifted_list (T : List AffineSite) (j t : ℕ) :
    values (T.map fun u => shifted u j) t=values T (t+j) := by
  simp [values,List.map_map,Function.comp_def,shifted_value]

private theorem values_append (A B : List AffineSite) (t : ℕ) :
    values (A++B) t=values A t*values B t := by simp [values]

theorem earlier_product (B : List AffineSite) (D t : ℕ) :
    values (earlier B D) t=∏ j∈range D,values B (t+j) := by
  induction D with
  | zero => simp [earlier,values]
  | succ D ih =>
    rw [prod_range_succ,←ih]
    simp only [earlier,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [values_append,shifted_list]

private theorem integral_multiple (A B : List AffineSite) (D t j : ℕ) (hj : j∈range D) (c : ℤ) :
    ∃ z : ℤ, (z:ℚ)=values (earlier B D) t*(c:ℚ)*quotient A B (t+j) := by
  obtain ⟨b,eq⟩ := (earlier_product B D t).symm ▸ dvd_prod_of_mem (fun i => values B (t+i)) hj
  refine ⟨(b:ℤ)*c*values A (t+j),?_⟩
  have pos : (values B (t+j):ℚ)≠0 := by exact_mod_cast (values_pos B _).ne'
  rw [eq,quotient];push_cast;field_simp

theorem divides_at_relation (A B : List AffineSite) (D t : ℕ) (c : ℕ → ℤ) (lead : ℤ)
    (rel : (∑ j∈range D, (c j:ℚ)*quotient A B (t+j))+(lead:ℚ)*quotient A B (t+D)=0) :
    values B (t+D) ∣ lead.natAbs*values A (t+D)*values (earlier B D) t := by
  let before := values (earlier B D) t
  choose z hz using fun j : ↥(range D) => integral_multiple A B D t j j.property (c j)
  let S : ℤ := ∑ j : ↥(range D),z j
  have sm : (S:ℚ) = (before:ℚ)*(∑ j∈range D, (c j:ℚ)*quotient A B (t+j)) := by
    simp only [S,Int.cast_sum]
    rw [mul_sum,←sum_attach (range D)]
    change ∑ i∈(range D).attach,(z i:ℚ)=_
    apply sum_congr rfl
    intro i _
    simpa [before,mul_assoc] using hz i
  have pos : (values B (t+D):ℚ)≠0 := by exact_mod_cast (values_pos B _).ne'
  have eq : ((values B (t+D):ℤ)*(-S):ℚ)=(lead:ℚ)*values A (t+D)*before := by
    simp only [sm,Int.cast_natCast]
    change _+(lead:ℚ)*((values A (t+D):ℚ)/values B (t+D))=0 at rel
    field_simp [pos] at rel
    linear_combination - (before:ℚ)*rel
  have zeq : (values B (t+D):ℤ)*(-S)=lead*values A (t+D)*before := by exact_mod_cast eq
  have dv : (values B (t+D):ℤ) ∣ lead*values A (t+D)*before := ⟨-S,zeq.symm⟩
  simpa [before,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr dv

#print axioms divides_at_relation
end Arxiv.«2211.10788».HosoyaQuotients
