import Green51ActualSurvivorDeviation
import Green51MeanCorrectionCapacity
import Green51SparseAdaptiveRepairWindow

/-! # A finite upper probability for adaptive correction of every label pattern -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima Green51RandomCubicWindow
open Green51AdaptiveShearRepair Green51LabelledOmissions Green51LabelledCoverPaths Green51BalancedOmissions Green51EvenRelationCovers
open scoped Classical

namespace Green51RepairCapacity

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem high_fibre_bound (w : F) (n k : ℕ) :
    let q := (Fintype.card K:ℝ)
    event_mean (fun v : Fin n → Kˣ×K => 2^k≤(pairedFibres (historyMap (embedUnits n (sampleCoordinates v))) (fun _ => w)).card) ≤
      n/q+(1+2*q^2*rate n)/(2:ℝ)^k := by
  let C := fun u : Fin n → K×K => (pairedFibres (historyMap u) (fun _ => w)).card
  let P := fun u : Fin n → K×K => 2^k≤C u
  have eq := event_equivalence (sampleCoordinates (I:=Fin n) (K:=K)) (fun v => P (embedUnits n v))
  have cut := (abs_le.mp (puncture_error n P)).2
  have mark := marked_tail (fun u => (C u:ℝ)) (fun _ => by positivity) (show 0<(2:ℝ)^k by positivity)
  have conv : event_mean P=event_mean (fun u => (2:ℝ)^k≤(C u:ℝ)) := by
    apply congrArg event_mean
    funext u
    apply propext
    dsimp only [P]
    exact_mod_cast (Iff.rfl : 2^k≤C u ↔ 2^k≤C u)
  change event_mean (fun v => P (embedUnits n (sampleCoordinates v)))≤_
  rw [eq]
  have full := (conv.le.trans mark).trans (div_le_div_of_nonneg_right (paired_mean (K:=K) w n) (by positivity : 0≤(2:ℝ)^k))
  linarith

theorem finite_capacity_bound {m n : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m) (e k : ℕ)
    (z : (Fin n → Kˣ×K) → Fin n → K) :
    let q := (Fintype.card K:ℝ)
    let d := 2^(e+m)-3
    let μ := ((cells K d).card:ℝ)*rate n
    (k:ℝ)<μ → event_mean (fun v => shatters m e (z v) v) ≤
      μ/(μ-k)^2 + (n/q+(1+2*q^2*rate n)/(2:ℝ)^k) := by
  dsimp only
  let d := 2^(e+m)-3
  let w := -(Algebra.trace F K 1+1)
  let S := fun v : Fin n → Kˣ×K => rowLabels (cells K d) w v
  let C := fun v : Fin n → Kˣ×K => (pairedFibres (historyMap (embedUnits n (sampleCoordinates v))) (fun _ => w)).card
  intro gap
  have low := lower_survivors (cells K d) (fun p hp => by
    obtain ⟨h,_,eq⟩ := mem_image.mp (mem_product.mp hp).1
    exact eq ▸ pow_ne_zero _ h.ne_zero) w n k gap
  have high := high_fibre_bound (K:=K) w n k
  apply le_trans _ (add_le_add low high)
  apply union_upper
  intro v shatter
  by_cases small : (S v).card<k
  · exact Or.inl small
  · have full := physical_capacity hm dim (z v) e v shatter
    exact Or.inr ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt small)).trans full)

end Green51RepairCapacity

#print axioms Green51RepairCapacity.high_fibre_bound
#print axioms Green51RepairCapacity.finite_capacity_bound
