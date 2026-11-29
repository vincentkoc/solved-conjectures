import Erdos722LabelledSubgroupCensus
import Erdos722NormalizedSubgroupCounts

/-! # Normalized counts of actual point subgroups as a discrete measure -/

namespace Erdos722.SlopeLimit
open Finset SlopeCensus FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods ThreeColourRows
noncomputable section
attribute [local instance] cubeOrder cubeDec

theorem fibre_sum {A B : Type*} [Finite A] (f : A → B) :
    HasSum (fun b => (Nat.card {a // f a=b}:ℝ)) (Nat.card A:ℝ) := by
  classical
  let := Fintype.ofFinite A
  have each (a : A) (_ : a∈(univ:Finset A)) : HasSum (fun b => if b=f a then (1:ℝ) else 0) 1 :=
    hasSum_ite_eq (f a) 1
  have sum := hasSum_sum each
  have flip (b : B) (x : A) : (b=f x)=(f x=b) := propext eq_comm
  simpa only [sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype,flip,
    sum_const,card_univ,nsmul_eq_mul,mul_one] using sum

variable {d : ℕ} (hd : 3≤d) (g : Gauge d) (off : BlockOffsets (cubeRule d))

theorem occupied (H : Attainable hd g off) :
    SlopeCensus.multiplicity d (groupKey hd g off H)≠0 := by
  rw [←group_stratum hd g off]
  let : Nonempty {J : Attainable hd g off // groupKey hd g off J=groupKey hd g off H} := ⟨⟨H,rfl⟩⟩
  exact Nat.card_pos.ne'

theorem group_fibre_weight (z : Parts) :
    (Nat.card {H : Attainable hd g off // offsets d (groupKey hd g off H)=z}:ℝ)/scale d=weight d z := by
  classical
  rw [weight]
  by_cases ok : fits d z
  · rw [if_pos ok,←group_stratum hd g off]
    have eq (H : Attainable hd g off) : offsets d (groupKey hd g off H)=z ↔ groupKey hd g off H=decode d z := by
      constructor
      · intro e
        exact (decode_offsets (occupied hd g off H)).2.symm.trans (congrArg (decode d) e)
      · exact fun e => e ▸ offsets_decode d z ok
    rw [Nat.card_congr (Equiv.subtypeEquivRight eq)]
  · rw [if_neg ok]
    let : IsEmpty {H : Attainable hd g off // offsets d (groupKey hd g off H)=z} :=
      ⟨fun H => ok (H.2 ▸ (decode_offsets (occupied hd g off H.1)).1)⟩
    simp

theorem group_weight_sum :
    HasSum (weight d) ((Nat.card (Attainable hd g off):ℝ)/scale d) := by
  have h := (fibre_sum (fun H : Attainable hd g off => offsets d (groupKey hd g off H))).div_const (scale d)
  exact h.congr_fun (fun z => (group_fibre_weight hd g off z).symm)

#print axioms group_weight_sum
end
end Erdos722.SlopeLimit