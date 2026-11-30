import Green51WordMultiplicityCounts
import Green51ProductColumnSets

/-! # Column fillings of a prescribed size pattern -/

open scoped Pointwise

open Finset
namespace Green51OccupancyTypes
open scoped Classical Pointwise
variable (H : Type*) [Fintype H] [DecidableEq H]
variable {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

noncomputable def fillings (s : J → ℕ) (w : K → J) :=
  Fintype.piFinset (fun k => (univ : Finset H).powersetCard (s (w k)))

theorem filling_mem {s : J → ℕ} {w : K → J} {c : K → Finset H} :
    c∈fillings H s w ↔ ∀ k,(c k).card=s (w k) := by
  classical
  simp [fillings,Fintype.mem_piFinset]

theorem filling_count (s : J → ℕ) (w : K → J) :
    (fillings H s w).card=∏ j:J,(Fintype.card H).choose (s j)^multiplicity w j := by
  classical
  simp only [fillings,Fintype.card_piFinset,card_powersetCard,card_univ]
  simpa only [prod_const,multiplicity] using
    (Finset.prod_fiberwise' (univ : Finset K) w (fun j => (Fintype.card H).choose (s j))).symm

theorem fillings_disjoint {s : J → ℕ} (inj : Function.Injective s) {v w : K → J} (diff : v≠w) :
    Disjoint (fillings H s v) (fillings H s w) := by
  rw [Finset.disjoint_left]
  intro c hv hw
  exact diff (funext (fun k => inj (((filling_mem H).mp hv k).symm.trans ((filling_mem H).mp hw k))))

noncomputable def column_families (K : Type*) [Fintype K] [DecidableEq K] (s m : J → ℕ) :=
  (words K m).biUnion (fillings H s)

theorem family_count (s m : J → ℕ) (inj : Function.Injective s) :
    (column_families H K s m).card=(words K m).card*∏ j:J,(Fintype.card H).choose (s j)^m j := by
  classical
  unfold column_families
  rw [card_biUnion (fun v _ w _ h => fillings_disjoint H inj h)]
  have h (w : K → J) (hw : w∈words K m) : multiplicity w=m := (mem_filter.mp hw).2
  simp only [filling_count]
  calc
    _ = ∑ _w∈words K m,∏ j:J,(Fintype.card H).choose (s j)^m j := sum_congr rfl (fun w hw => by rw [h w hw])
    _ = _ := by simp

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.fillings
#print axioms Green51OccupancyTypes.filling_mem
#print axioms Green51OccupancyTypes.filling_count
#print axioms Green51OccupancyTypes.fillings_disjoint
#print axioms Green51OccupancyTypes.column_families
#print axioms Green51OccupancyTypes.family_count
