import Green33ComplementAveragedRows
import Green33ProjectionPowerBudget
import Green33ComplementSecondOrder

/-! Joint second-order obstruction for finite bases with additive complements. -/

namespace Green33Projection

open Finset Filter Green33MixedKernel Green33Multiplicity Green33ReflectionRigidity
open scoped Pointwise Classical Topology

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem bounded_cost_size (B C : Finset G) (BB : B+B=univ) (BC : B+C=univ)
    (k : ℕ) (fibers : ∀ z, (univ.filter (fun y : G => y+y=z)).card ≤ k)
    (h : ℝ) (hh : 0 ≤ h)
    (basis : (B.card:ℝ)^2 ≤ 2*Fintype.card G+h*B.card)
    (cover : (B.card:ℝ)*C.card ≤ Fintype.card G+h*B.card) :
    (B.card:ℝ) ≤ (256*((k:ℝ)+1)*(h+1))^6 := by
  obtain ⟨s,_,maxR⟩ := exists_max_image univ (reps B) univ_nonempty
  obtain ⟨t,_,maxM⟩ := exists_max_image univ (fun i => (shiftOverlap B C i).card) univ_nonempty
  let e := B.card*C.card-Fintype.card G
  have mass := mixed_surplus B C BC
  have ecount : B.card*C.card=Fintype.card G+e := by dsimp [e]; omega
  let m := (shiftOverlap B C t).card
  let r := reps B s
  let p := (projection B C s).card
  have avg := averaged_row_bound B C s BB BC m (fun i => maxM i (mem_univ _))
  rw [mix_self] at avg
  have exc := exceptional_cost B C s BC k fibers
  have row : C.card*(2*C.card+r) ≤ B.card*C.card+(m+1)*e+k*p+2*C.card := by
    change C.card*(2*C.card+r) ≤ B.card*C.card+m*e+_+_ at avg
    change _ + _ ≤ k*p+_ at exc
    rw [Nat.add_mul,one_mul]
    omega
  have overlap := shift_overlap_cost B C BC t
  have mc : m ≤ C.card := card_filter_le ..
  have overlap' : m^2 ≤ m+2*e := by
    change m^2 + _ ≤ m + _ at overlap
    rw [ecount,Nat.mul_add] at overlap
    omega
  have proj : p^6 ≤ C.card^8*B.card^3 := projection_bound B C s
  have hs : 1 ≤ r := (cover_counts_le B BB s).1
  have countR : (B.card : ℝ)*C.card = Fintype.card G+(e:ℝ) := by exact_mod_cast ecount
  exact profile_power_budget (b := (B.card:ℝ)) (k := (k:ℝ)) (h := h) (c := (C.card:ℝ)) (n := (Fintype.card G:ℝ)) (e := (e:ℝ))
    (r := (r:ℝ)) (m := (m:ℝ)) (p := (p:ℝ)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast hs) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hh (by exact_mod_cast mc)
    countR (by exact_mod_cast order_bound B BB) basis (by linarith only [cover,countR])
    (cap_surplus B BB r (fun i => maxR i (mem_univ _)))
    (by exact_mod_cast overlap') (by exact_mod_cast proj) (by exact_mod_cast row)

theorem joint_excess_power (B C : Finset G) (BB : B+B=univ) (BC : B+C=univ)
    (k : ℕ) (fibers : ∀ z, (univ.filter (fun y : G => y+y=z)).card ≤ k) :
    (B.card:ℝ) ≤ (256*((k:ℝ)+1)*
      (max (basisDefect B.card (Fintype.card G))
        (coverDefect B.card C.card (Fintype.card G))+1))^6 := by
  have hit : (0:G)∈B+B := BB ▸ mem_univ _
  obtain ⟨a,ha,_,_,_⟩ := mem_add.mp hit
  have bp : (0:ℝ)<B.card := by exact_mod_cast card_pos.mpr (show B.Nonempty from ⟨a,ha⟩)
  have mass := mixed_surplus B C BC
  have ordinary : Fintype.card G ≤ B.card*C.card := by omega
  have non : 0 ≤ coverDefect B.card C.card (Fintype.card G) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast ordinary)) bp.le
  let h := max (basisDefect B.card (Fintype.card G)) (coverDefect B.card C.card (Fintype.card G))
  apply bounded_cost_size B C BB BC k fibers h (non.trans (le_max_right ..))
  · have raw := (div_le_iff₀ bp).mp (show basisDefect B.card (Fintype.card G) ≤ h from le_max_left ..)
    linarith only [raw]
  · have raw := (div_le_iff₀ bp).mp
      (show coverDefect B.card C.card (Fintype.card G) ≤ h from le_max_right ..)
    linarith only [raw]

theorem joint_excess_tendsto {ι : Type*} (l : Filter ι) {K : ι → Type*}
    [∀ i, AddCommGroup (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    (B C : (i : ι) → Finset (K i)) (BB : ∀ i, B i+B i=univ) (BC : ∀ i, B i+C i=univ)
    (k : ℕ) (fibers : ∀ i z, (univ.filter (fun y : K i => y+y=z)).card ≤ k)
    (growth : Tendsto (fun i => ((B i).card:ℝ)) l atTop) :
    Tendsto (fun i => max (basisDefect (B i).card (Fintype.card (K i)))
      (coverDefect (B i).card (C i).card (Fintype.card (K i)))) l atTop := by
  apply tendsto_atTop.mpr
  intro H
  let h := max H 0
  filter_upwards [tendsto_atTop.mp growth ((256*((k:ℝ)+1)*(h+1))^6+1)] with i hi
  by_contra! small
  have hit : (0:K i)∈B i+B i := BB i ▸ mem_univ _
  obtain ⟨a,ha,_,_,_⟩ := mem_add.mp hit
  have bp : (0:ℝ)<(B i).card := by exact_mod_cast card_pos.mpr (show (B i).Nonempty from ⟨a,ha⟩)
  have less := small.le.trans (le_max_left H 0)
  have d := (div_le_iff₀ bp).mp (le_trans (le_max_left ..) less)
  have e := (div_le_iff₀ bp).mp (le_trans (le_max_right ..) less)
  change ((B i).card:ℝ)^2 - 2*Fintype.card (K i) ≤ h*(B i).card at d
  change ((B i).card:ℝ)*(C i).card - Fintype.card (K i) ≤ h*(B i).card at e
  have bound := bounded_cost_size (B i) (C i) (BB i) (BC i) k (fibers i) h (le_max_right ..)
    (by linarith only [d]) (by linarith only [e])
  linarith only [hi,bound]

#print axioms bounded_cost_size
#print axioms joint_excess_power
#print axioms joint_excess_tendsto

end Green33Projection
