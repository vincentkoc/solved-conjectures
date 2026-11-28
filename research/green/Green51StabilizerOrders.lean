import Green51StabilizerWitnesses
import Green51StabilizerChain
import Green51TwentyLabelCount

/-! # Exact stabilizer orders from certified point orbits -/

open Finset MulAction Green51FrameGrowth Green51TwentyCodeModels Green51TwentyLabelCount
open Green51SiteStabilizer Green51StabilizerColors Green51StabilizerWitnesses
namespace Green51StabilizerOrders

noncomputable def mass (k : Fin 21) (s : Finset Point) :=
  Nat.card (fixingSubgroup (G k) (s : Set Point))

theorem root (k : Fin 21) : mass k ∅=symmetryCount k := by
  have full : ∀ k : Fin 21,∀ j : Fin 13,∃ i,site k i=vertex j := by decide +kernel
  rw [mass,Finset.coe_empty,fixingSubgroup_empty]
  exact (Nat.card_congr (Subgroup.topEquiv (G := G k)).toEquiv).trans
    (group_card (site k) (injective_site k) (full k))

theorem finish {k : Fin 21} {s : Finset Point} {c : ℕ}
    (h : Stable k s c) (distinct : ∀ i j : Point,color c i=color c j → i=j) : mass k s = 1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨1,?_⟩
  intro g
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro i
  exact distinct _ _ (h g.val ((mem_fixingSubgroup_iff (G k)).mp g.property) i)

def targets (ws : List (Point × ℕ)) : Finset Point := (ws.map Prod.fst).toFinset

theorem step {k : Fin 21} {s : Finset Point} {c : ℕ} (x : Point)
    (ws : List (Point × ℕ)) (n : ℕ) (stable : Stable k s c)
    (upper : ∀ i : Point,color c i=color c x → i∈targets ws)
    (maps : ws.all (fun w => decide (WitnessOK k s x w))=true) (size : (targets ws).card=n) :
    mass k s = n * mass k (insert x s) := by
  let H := fixingSubgroup (G k) (s : Set Point)
  have eq : orbit H x = (targets ws : Set Point) := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact upper _ (stable g.val ((mem_fixingSubgroup_iff (G k)).mp g.property) x)
    · intro hy
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      obtain ⟨valid,fixes,moves⟩ := of_decide_eq_true (List.all_eq_true.mp maps w hw)
      obtain ⟨g,hg⟩ := realizes valid
      have hg' : g∈H := (mem_fixingSubgroup_iff (G k)).mpr (fun i hi => (hg i).trans (fixes i hi))
      exact ⟨⟨g,hg'⟩,(hg x).trans moves⟩
  have num : Nat.card (orbit H x)=n := by
    rw [eq]
    change Nat.card ↥(targets ws)=n
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using size
  have f := Green51StabilizerChain.step (G k) (s : Set Point) x
  rw [num] at f
  simpa only [mass,Finset.coe_insert] using f

end Green51StabilizerOrders
#print axioms Green51StabilizerOrders.root
#print axioms Green51StabilizerOrders.finish
#print axioms Green51StabilizerOrders.step
