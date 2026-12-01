import HosoyaPrimeBitPatterns
import HosoyaNeighborPrimeLanguages

/-! The whole-triangle prime questions as prime words in an explicit regular language. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

def primeLanguage (s : List Bool) : Prop :=
  (∃ n,s=true::zeros n) ∨ InteriorBits s

theorem rowword_iff_bits {r p : ℕ} : RowWord r p.zeckendorf ↔
    ∃ s,InteriorBits s ∧ s.length+1=r ∧ bitValue s=p := by
  constructor
  · intro w
    obtain ⟨s,h,l,v⟩:=word_to_bits w
    exact ⟨s,h,l,v.trans (sum_zeckendorf_fib p)⟩
  · rintro ⟨s,h,rfl,rfl⟩
    obtain ⟨w,hw,v⟩:=bits_to_word h
    obtain ⟨a,d,_,_,wd⟩:=word_has_cell hw
    have e : bitValue s=halfCell a d := by rw [←v,wd,sum_zeckendorf_fib]
    rwa [e,←wd]

theorem contains_prime_language {p : ℕ} (hp : 13 ≤ p) :
    (∃ r,rowHas r p) ↔ ∃ s,primeLanguage s ∧ bitValue s=p := by
  constructor
  · intro e
    obtain ⟨b,w⟩|w:=(all_rows_iff_digits hp).mp e
    · have v:=congrArg (fun l : List ℕ=>(l.map fib).sum) w
      simp only [sum_zeckendorf_fib,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at v
      have hb : 2 ≤ b := by by_contra! small;interval_cases b <;> simp [Nat.fib] at v <;> omega
      exact ⟨true::zeros (b-2),Or.inl ⟨_,rfl⟩,by simp [bitValue,zeros,show b-2+2=b by omega,v]⟩
    · obtain ⟨s,h,_,v⟩:=rowword_iff_bits.mp w
      exact ⟨s,Or.inr h,v⟩
  · rintro ⟨s,(⟨n,rfl⟩|h),rfl⟩
    · exact ⟨n+3,row_half.mpr ⟨0,n+2,by omega,by simp [bitValue,zeros,boundary_cell]⟩⟩
    · obtain ⟨w,hw,v⟩:=bits_to_word h
      obtain ⟨a,d,_,_,cellValue⟩:=word_has_cell hw
      exact ⟨_,row_half.mpr ⟨a,d,rfl,by rw [←v,cellValue,sum_zeckendorf_fib];rfl⟩⟩

theorem paper_triangle_primes_iff_regular : paperTrianglePrimes ↔
    Set.Infinite {p : ℕ | p.Prime ∧ ∃ s,primeLanguage s ∧ bitValue s=p} := by
  apply infinite_congr_tail _ _ 13
  intro p hp
  exact and_congr_right fun _=>contains_prime_language hp

theorem paper_prime_free_iff_regular : paperPrimeFree ↔ ∀ B : ℕ,∃ r>B,
    r%3≠1 ∧ ¬(fib (r-1)).Prime ∧
    ∀ s,InteriorBits s → s.length+1=r → ¬(bitValue s).Prime := by
  rw [paperPrimeFree,Set.infinite_iff_exists_gt]
  constructor
  · intro h B
    obtain ⟨r,⟨cl,free⟩,gt⟩:=h (max 5 B)
    have no:=(prime_free_iff_words (by omega)).mp free
    exact ⟨r,by omega,cl,no.1,fun s hs len pp=>no.2 _ pp (rowword_iff_bits.mpr ⟨s,hs,len,rfl⟩)⟩
  · intro h B
    obtain ⟨r,gt,cl,edge,no⟩:=h (max 5 B)
    refine ⟨r,⟨cl,(prime_free_iff_words (by omega)).mpr ⟨edge,?_⟩⟩,by omega⟩
    intro p pp w
    obtain ⟨s,hs,len,v⟩:=rowword_iff_bits.mp w
    exact no s hs len (v ▸ pp)

#print axioms paper_triangle_primes_iff_regular
#print axioms paper_prime_free_iff_regular
end Arxiv.«2211.10788».DeterminantRows
