import Green51AffineQueryRanks
import Green51QueryLikelihoodSupport

/-! # Averaging the unsupported anchors over the independent query differences -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Finset Green53BasisHoles
open scoped Classical

def splitSamples (d h : ℕ) : (Fin (h+1) → Cube d) ≃ Cube d × (Fin h → Cube d) :=
  (Green51ConditionalPlaneRanks.coordinates d h).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.piComm (fun _ _ => ZMod 2)))

theorem span_sum {d : ℕ} (U : Submodule (ZMod 2) (Cube d)) (w : Cube d) :
    (∑ x : Cube d,if x-w∈U then (1:ℕ) else 0)=Fintype.card U := by
  calc
    _ = ∑ x : Cube d,if x∈U then (1:ℕ) else 0 :=
      Fintype.sum_equiv (Equiv.subRight w) _ _ (fun _ => rfl)
    _ = _ := by
      rw [←sum_filter]
      simp only [sum_const,smul_eq_mul,mul_one]
      exact (Fintype.card_subtype (fun x => x∈U)).symm

theorem unsupported_count {d h : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) (pos : 0<(avoiding D).card) :
    (univ.filter (fun a : Fin (h+1) → Cube d => likelihood (fun s : ↥(avoiding D) => s.val) a=0)).card=
      ∑ u : Fin h → Cube d,Fintype.card (joined D w u) := by
  let L := fun a : Fin (h+1) → Cube d => likelihood (fun s : ↥(avoiding D) => s.val) a
  let test := fun z : Cube d × (Fin h → Cube d) => if z.1-w∈joined D w z.2 then (1:ℕ) else 0
  calc
    _ = ∑ a,if L a=0 then 1 else 0 := by rw [←sum_filter];simp [L]
    _ = ∑ z,test z := Fintype.sum_equiv (splitSamples d h) _ _ (fun a => by
      change (if L a=0 then (1:ℕ) else 0)=if a 0-w∈joined D w (fun i : Fin h => a i.succ-a 0) then 1 else 0
      have criterion := unsupported_criterion D hw a pos
      by_cases z : L a=0
      · rw [if_pos z,if_pos (criterion.mp z)]
      · rw [if_neg z,if_neg (fun m => z (criterion.mpr m))])
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_comm]
      exact sum_congr rfl fun u _ => span_sum (joined D w u) w

theorem rank_average {d h : ℕ} (D : Finset (Cube d)) {w : Cube d} (hw : w∈D) (pos : 0<(avoiding D).card)
    (mass : ∑ a : Fin (h+1) → Cube d,likelihood (fun s : ↥(avoiding D) => s.val) a=Fintype.card (Fin (h+1) → Cube d)) :
    variation (fun a : Fin (h+1) → Cube d => likelihood (fun s : ↥(avoiding D) => s.val) a)=
    (∑ u : Fin h → Cube d,(2:ℝ)^(Module.finrank (ZMod 2) (joined D w u)))/(2:ℝ)^(d*(h+1)) := by
  rw [variation_exact D hw (Nat.zero_lt_succ _) mass,unsupported,unsupported_count D hw pos]
  have dim (u : Fin h → Cube d) : Fintype.card (joined D w u)=2^Module.finrank (ZMod 2) (joined D w u) := by
    rw [Module.card_eq_pow_finrank (K:=ZMod 2)];rfl
  simp only [dim,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat,Fintype.card_fun,Fintype.card_fin]
  rw [show Fintype.card (ZMod 2)=2 by decide]
  push_cast
  rw [pow_mul]

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.span_sum
#print axioms Green51HiddenFlatSampling.unsupported_count
#print axioms Green51HiddenFlatSampling.rank_average
