import Erdos478PrimeTaggedProducts

/-! Trial division in descending degree decodes the product of the selected
weights without searching the power set. -/
namespace Erdos478.ScalarPeaks
open Finset
variable {I : Type*} [LinearOrder I]

def decodeTags (p b : I → ℕ) : List I → ℕ → List I
  | [],_ => []
  | i::tail,n => if p i∣n then i::decodeTags p b tail (n/b i) else decodeTags p b tail n

def listCode (b : I → ℕ) (S : Finset I) (l : List I) := ((l.filter fun i ↦ i∈S).map b).prod

theorem decode_tags_correct (p b : I → ℕ) (pr : ∀ i,(p i).Prime)
    (pos : ∀ i,0<b i) (tag : ∀ i,p i∣b i) (prior : ∀ i j,j < i → ¬p i∣b j)
    (S : Finset I) (l : List I) (desc : l.Pairwise (· > ·)) :
    decodeTags p b l (listCode b S l)=l.filter (fun i ↦ i∈S) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨small,order⟩ := List.pairwise_cons.mp desc
    have free : ¬p i∣listCode b S l := by
      intro h
      have inj : (l.filter fun j ↦ decide (j∈S)).Nodup := order.nodup.filter _
      rw [listCode,← List.prod_toFinset b inj] at h
      obtain ⟨j,hj,div⟩ := ((pr i).prime.dvd_finsetProd_iff b).mp h
      have mem := (List.mem_filter.mp (List.mem_toFinset.mp hj)).1
      exact prior i j (small j mem) div
    by_cases h : i∈S
    · have code : listCode b S (i::l)=b i*listCode b S l := by simp [listCode,h]
      rw [code,decodeTags,if_pos ((tag i).trans (dvd_mul_right _ _)),Nat.mul_div_cancel_left _ (pos i),ih order]
      simp [h]
    · have code : listCode b S (i::l)=listCode b S l := by simp [listCode,h]
      rw [code,decodeTags,if_neg free,ih order]
      simp [h]

#print axioms decodeTags
#print axioms listCode
#print axioms decode_tags_correct
end Erdos478.ScalarPeaks
