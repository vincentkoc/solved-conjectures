import Erdos478EndpointPatternCertificate
import Erdos478BoundedProgressionTriples

/-! A finite family of endpoint patterns gives one polynomial for every
bounded choice of gap lengths, endpoints and pattern lengths. -/
namespace Erdos478.AffineEndpointSets
open Finset ProgressionErasures MvPolynomial
open scoped Classical
noncomputable section

def boundedWords {α : Type*} (A : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n+1 => insert [] ((A ×ˢ boundedWords A n).image (fun w => w.1::w.2))

theorem mem_boundedWords {α : Type*} (A : Finset α) (n : ℕ) (L : List α) :
    L∈boundedWords A n ↔ L.length≤n ∧ ∀ x∈L,x∈A := by
  induction n generalizing L with
  | zero => cases L <;> simp [boundedWords]
  | succ n ih =>
    cases L with
    | nil => simp [boundedWords]
    | cons x xs => simp [boundedWords,ih,and_assoc,and_left_comm,and_comm]

abbrev Form (s : ℕ) := MvPolynomial (Fin s) ℤ

def Regular {s : ℕ} (P : Form s) : Prop := ∀ a : Fin s → ℤ,(∑ i,a i)≠0 → eval a P≠0

def Exceptional {s : ℕ} (P : Form s) (p H : ℕ) : Prop :=
  ∃ a : Fin s → ℤ,(∀ i,(a i).natAbs≤H) ∧ (∑ i,a i)≠0 ∧ p∣(eval a P).natAbs

def patterns (s K : ℕ) :=
  ((boundedWords ((univ : Finset (Fin s)) ×ˢ endpointTypes K) s) ×ˢ endpointTypes K).filter
    (fun w => patternDegree w.1<w.2.length)

def obstruction (s K : ℕ) : Form s := ∏ w∈patterns s K,patternForm w.1 w.2

theorem obstruction_regular (s K : ℕ) : Regular (obstruction s K) := by
  intro a nz
  rw [obstruction,map_prod]
  exact prod_ne_zero_iff.mpr (fun w hw => pattern_nonzero _ _ (mem_filter.mp hw).2 a nz)

theorem obstruction_witness {p H s K : ℕ} {L : List (Entries s)} {z : EndpointType}
    (size : L.length≤s) (bounded : ∀ i∈L,i.2∈endpointTypes K) (last : z∈endpointTypes K)
    (gap : patternDegree L<z.length) (bad : Exceptional (patternForm L z) p H) :
    Exceptional (obstruction s K) p H := by
  have word := (mem_boundedWords ((univ : Finset (Fin s)) ×ˢ endpointTypes K) s L).mpr
    ⟨size,fun i hi => mem_product.mpr ⟨mem_univ _,bounded i hi⟩⟩
  have mem : (L,z)∈patterns s K := mem_filter.mpr ⟨mem_product.mpr ⟨word,last⟩,gap⟩
  obtain ⟨a,short,nz,dv⟩ := bad
  refine ⟨a,short,nz,dv.trans ?_⟩
  rw [obstruction,map_prod]
  let F (w : List (Entries s) × EndpointType) := eval a (patternForm w.1 w.2)
  obtain ⟨q,eq⟩ := dvd_prod_of_mem F mem
  change (F (L,z)).natAbs∣(∏ w∈patterns s K,F w).natAbs
  exact ⟨q.natAbs,by rw [eq,Int.natAbs_mul]⟩

#print axioms mem_boundedWords
#print axioms obstruction_regular
#print axioms obstruction_witness
end
end Erdos478.AffineEndpointSets
