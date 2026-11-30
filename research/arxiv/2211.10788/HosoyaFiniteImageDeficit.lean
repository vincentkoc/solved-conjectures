import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! A map with a missing value has few fibres whose cardinality differs from one if its image is large. -/
namespace Arxiv.«2211.10788».PolynomialPrimeSupport
open Finset
open scoped Classical
noncomputable section
variable {K : Type*} [Fintype K]

def multiplicity (f : K → K) (y : K) := (univ.filter fun x => f x=y).card
def badFibres (f : K → K) : Finset K := univ.filter (fun y => multiplicity f y≠1)
def imageSize (f : K → K) := (univ.image f).card

theorem multiplicity_pos {f : K → K} {y : K} : 0 < multiplicity f y ↔ y∈univ.image f := by
  simp [multiplicity,card_pos,Finset.Nonempty]

theorem fibre_sum {R : Type*} [CommSemiring R] (f : K → K) (w : K → R) :
    ∑ x,w (f x)=∑ y,(multiplicity f y:R)*w y := by
  classical
  calc ∑ x,w (f x)=∑ y,∑ x∈univ.filter (fun x => f x=y),w (f x) := by
         symm;exact sum_fiberwise_of_maps_to (fun i _ => mem_univ (f i)) _
       _ = _ := by
         apply sum_congr rfl;intro y _
         calc _ = ∑ _x∈univ.filter (fun x => f x=y), w y := by
                   apply sum_congr rfl;intro x hx;rw [(mem_filter.mp hx).2]
              _ = _ := by simp [multiplicity]

theorem bad_card_le (f : K → K) :
    (badFibres f).card≤2*(Fintype.card K-imageSize f) := by
  let I := univ.image f
  let R := univ.filter (fun y => 1<multiplicity f y)
  have one (y : K) : (if y∈I then 1 else 0)+(if y∈R then 1 else 0)≤multiplicity f y := by
    by_cases hy : y∈I
    · have keep := multiplicity_pos.mpr hy
      by_cases hr : 1<multiplicity f y <;> simp [R,hy,hr] <;> omega
    · have zero : multiplicity f y=0 := Nat.eq_zero_of_not_pos (fun h => hy (multiplicity_pos.mp h))
      simp [R,hy,zero]
  have total := sum_le_sum (s:=univ) (fun y _ => one y)
  have full := fibre_sum (R:=ℕ) f (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,Nat.cast_id] at full
  rw [←full,sum_add_distrib] at total
  simp only [←card_filter] at total
  have a : univ.filter (fun y => y∈I)=I := by ext;simp
  have b : univ.filter (fun y => y∈R)=R := by ext;simp
  rw [a,b] at total
  have sub : badFibres f ⊆ (univ\I) ∪ R := by
    intro y hy
    have ne := (mem_filter.mp hy).2
    by_cases h : y∈I
    · have hp := multiplicity_pos.mpr h
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by omega⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,h⟩)
  have cap := (card_le_card sub).trans (card_union_le ..)
  rw [card_sdiff_of_subset (subset_univ I),card_univ] at cap
  change (badFibres f).card≤2*(Fintype.card K-I.card)
  omega

#print axioms fibre_sum
#print axioms bad_card_le
end
end Arxiv.«2211.10788».PolynomialPrimeSupport
