import Green69GridMidpointPairs
import Green69LayerSphereLines

/-! A single three-sphere profile retains many midpoint codes across three distinct heights. -/
namespace Green69LayerMidpointBucket
open Finset Green69GridAffineCapacity Green69GridMidpointPairs Green69LayerSphereLines

def stamp {m r : ℕ} (hm : 3 ≤ m) (j : Fin 3) (x : Grid m r) : Grid m (r+1) :=
  Fin.cons (Fin.castLE hm j) x

def row {m r : ℕ} (c : Code m r) : Fin 3 → Grid m r := ![first c,middle c,last c]

def squared {m r : ℕ} (x : Grid m r) : ℕ := ∑ i, (x i).val^2

theorem squared_le {m r : ℕ} (x : Grid m r) : squared x ≤ r*m^2 := by
  calc _ ≤ ∑ _i : Fin r, m^2 := sum_le_sum fun i _ => Nat.pow_le_pow_left (x i).isLt.le _
       _ = _ := by simp

abbrev Profile (m r : ℕ) := Fin 3 → Fin (r*m^2+1)
def profile {m r : ℕ} (c : Code m r) : Profile m r :=
  fun i => ⟨squared (row c i),Nat.lt_succ_of_le (squared_le _)⟩

def codes {m r : ℕ} (b : Profile m r) : Finset (Code m r) := univ.filter fun c => profile c=b

theorem best (m r : ℕ) : ∃ b : Profile m r,
    ((m^2+1)/2)^r ≤ (r*m^2+1)^3*(codes b).card := by
  classical
  obtain ⟨b,_,hb⟩ := exists_max_image (univ : Finset (Profile m r)) (fun b => (codes b).card) univ_nonempty
  refine ⟨b,?_⟩
  have sum : (univ : Finset (Code m r)).card=∑ j : Profile m r, (codes j).card :=
    card_eq_sum_card_fiberwise (f:=profile) (fun _ _ => mem_univ _)
  calc ((m^2+1)/2)^r = (univ : Finset (Code m r)).card := by simp [Code,pair_count]
       _ = _ := sum
       _ ≤ ∑ _j : Profile m r, (codes b).card := sum_le_sum hb
       _ = _ := by simp [Profile]

def layer {m r : ℕ} (b : Profile m r) : Finset (Grid m (r+1)) :=
  univ.filter fun x => ∃ j : Fin 3, height x=j.val ∧ energy x=(b j).val

theorem layer_levels {m r : ℕ} (b : Profile m r) : ∃ B : ℕ → ℕ, ∀ x∈layer b,
    height x < 3 ∧ energy x=B (height x) := by
  let B (h : ℕ) := if hh : h < 3 then (b ⟨h,hh⟩).val else 0
  refine ⟨B,?_⟩
  intro x hx
  obtain ⟨j,hj,sq⟩ := (mem_filter.mp hx).2
  simp [hj,sq,B]

theorem stamp_mem {m r : ℕ} (hm : 3 ≤ m) (b : Profile m r) {c : Code m r}
    (hc : c ∈ codes b) (j : Fin 3) : stamp hm j (row c j) ∈ layer b := by
  refine mem_filter.mpr ⟨mem_univ _,j,by simp [height,stamp],?_⟩
  have h := congrFun (mem_filter.mp hc).2 j
  change ∑ i : Fin r, ((stamp hm j (row c j)) i.succ).val^2=(b j).val
  simpa [stamp,profile,squared] using congrArg Fin.val h

theorem stamp_midpoint {m r : ℕ} (hm : 3 ≤ m) (c : Code m r) :
    (2:ℝ) • lift (stamp hm 1 (row c 1)) =
      lift (stamp hm 0 (row c 0))+lift (stamp hm 2 (row c 2)) := by
  funext j
  cases j with
  | none => norm_num [lift]
  | some j =>
    refine Fin.cases ?_ (fun i => ?_) j
    · norm_num [stamp,lift]
    · simpa [row,stamp,lift] using congrFun (midpoint_lift c) (some i)

theorem stamp_distinct {m r : ℕ} {x y : Grid m r} (hm : 3 ≤ m) {i j : Fin 3}
    (h : i ≠ j) : stamp hm i x ≠ stamp hm j y := by
  intro e
  have same := congrArg (fun a : Fin m => a.val) (congrFun e 0)
  exact h (Fin.ext (by simpa [stamp] using same))

theorem stamp_injective {m r : ℕ} (hm : 3 ≤ m) (i : Fin 3) :
    Function.Injective (stamp (r:=r) hm i) := by
  intro x y e
  funext j
  simpa [stamp] using congrFun e j.succ

#print axioms Green69LayerMidpointBucket.stamp
#print axioms Green69LayerMidpointBucket.row
#print axioms Green69LayerMidpointBucket.squared
#print axioms Green69LayerMidpointBucket.squared_le
#print axioms Green69LayerMidpointBucket.Profile
#print axioms Green69LayerMidpointBucket.profile
#print axioms Green69LayerMidpointBucket.codes
#print axioms Green69LayerMidpointBucket.best
#print axioms Green69LayerMidpointBucket.layer
#print axioms Green69LayerMidpointBucket.layer_levels
#print axioms Green69LayerMidpointBucket.stamp_mem
#print axioms Green69LayerMidpointBucket.stamp_midpoint
#print axioms Green69LayerMidpointBucket.stamp_distinct
#print axioms Green69LayerMidpointBucket.stamp_injective
end Green69LayerMidpointBucket
