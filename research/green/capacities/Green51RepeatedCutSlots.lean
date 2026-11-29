import Green51PackedRowPartitions
import Green51OddRelationCharts

/-! # Collapsing repeated slots to binary cuts -/

namespace Green51AffineRows
open Finset
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def countSlot {b:ℕ} (P:Finset (ι×Fin b)) (i:ι) := (P.filter (fun p => p.1=i)).card
def collapse {b:ℕ} (P:Finset (ι×Fin b)) : Finset ι := univ.filter (fun i => Odd (countSlot P i))

theorem slot_sum {b:ℕ} (P:Finset (ι×Fin b)) (x:ι → Bit) :
    (∑ i∈collapse P,x i) = ∑ p∈P,x p.1 := by
  classical
  have bit (n:ℕ) : (n:Bit)=if Odd n then 1 else 0 := by
    by_cases e:Odd n
    · simpa [e] using ZMod.natCast_eq_one_iff_odd.mpr e
    · simpa [e] using (show ∀ a:Bit,a=0 ∨ a=1 by decide) (n:Bit) |>.resolve_right (fun q => e (ZMod.natCast_eq_one_iff_odd.mp q))
  calc
    _ = ∑ i,(countSlot P i:Bit)*x i := by simp [collapse,sum_filter,bit,ite_mul]
    _ = ∑ i,∑ p∈P.filter (fun p => p.1=i),x p.1 := by
      apply sum_congr rfl
      intro i _
      have eq := sum_congr (s₁:=P.filter (fun p => p.1=i)) (s₂:=P.filter (fun p => p.1=i)) rfl
        (fun p h => congrArg x (mem_filter.mp h).2)
      rw [eq,sum_const,nsmul_eq_mul];rfl
    _ = _ := sum_fiberwise_of_maps_to (fun p (_:p∈P) => mem_univ p.1) _

theorem missed_slots {b k:ℕ} (P:Fin k → Finset (ι×Fin b))
    (partition:∀ p,∃! j,p∈P j) (i:ι) :
    (univ.filter (fun j => i∈collapse (P j))).card≤b := by
  classical
  let S := univ.filter (fun j => i∈collapse (P j))
  have get (j:Fin k) (h:j∈S) : ∃ s:Fin b,(i,s)∈P j := by
    have odd : Odd (countSlot (P j) i) := (mem_filter.mp (mem_filter.mp h).2).2
    have pos : 0<countSlot (P j) i := by rw [Nat.odd_iff] at odd;omega
    obtain ⟨⟨a,s⟩,hp⟩ := card_pos.mp pos
    obtain ⟨inP,eq⟩ := mem_filter.mp hp
    exact ⟨s,eq ▸ inP⟩
  choose slot has using get
  have inject : Function.Injective (fun j:S => slot j.val j.property) := by
    intro j h eq
    change slot j.val j.property=slot h.val h.property at eq
    have p := has j.val j.property
    rw [eq] at p
    obtain ⟨q,_,unique⟩ := partition (i,slot h.val h.property)
    exact Subtype.ext ((unique _ p).trans (unique _ (has _ h.property)).symm)
  change S.card≤b
  rw [←Fintype.card_coe S]
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inject
theorem eval_sum (K:Submodule Bit (ι → Bit)) (P:Finset ι) (x:K) :
    readOn K P x=∑ i∈P,x.val i := by simp [readOn]

end Green51AffineRows

#print axioms Green51AffineRows.countSlot
#print axioms Green51AffineRows.collapse
#print axioms Green51AffineRows.slot_sum
#print axioms Green51AffineRows.missed_slots
#print axioms Green51AffineRows.eval_sum
