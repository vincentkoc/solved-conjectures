import Green51CutBudgetParity
import Green51CapacitatedCuts

/-! # Linear cuts at the rounded budget -/

namespace Green51CutCapacity
open Finset Green51GirthFrame Green53ParityThreshold
open scoped Classical
variable {G:Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

def Feasible (D:Finset G) (b k:ℕ) : Prop :=
  ∃ w:G → Fin k → F,∀ x d,d∈D → misses (w (x+d)) (w x)≤b

def capacity (g b:ℕ) : ℕ := b*g-2*((b*(g/3)+2)/3)

theorem budget_linear {D C:Finset G} (h:ShortestOddCircuit D C) (size:D.card≤Green51Nullity.rank D+4)
    (b k:ℕ) (fits:k≤capacity C.card b) : ∃ cut:Fin k → G →ₗ[F] F,
      ∀ d∈D,(univ.filter (fun j => cut j d=0)).card≤b := by
  classical
  obtain ⟨n,low,cut,rule⟩ := Green51FourCuts.multiple_cuts h size b
  have le : k≤n := by unfold capacity at fits;omega
  let e : Fin k ↪ Fin n := Fin.castLEEmb le
  refine ⟨fun i => cut (e i),fun d hd => ?_⟩
  let S := univ.filter (fun i => cut (e i) d=0)
  have sub : S.map e ⊆ univ.filter (fun j => cut j d=0) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  exact (card_map e).symm.le.trans ((card_le_card sub).trans (rule d hd))

theorem feasible_of_linear {D C:Finset G} (h:ShortestOddCircuit D C) (size:D.card≤Green51Nullity.rank D+4)
    {b k:ℕ} (fits:k≤capacity C.card b) : Feasible D b k := by
  obtain ⟨cut,le⟩ := budget_linear h size b k fits
  refine ⟨fun x i => cut i x,fun x d hd => ?_⟩
  simpa [misses,map_add] using le d hd

theorem cut_rounding (g b k t a:ℕ) (len:g=3*t+a) (short:a≤2) (odd:Odd g)
    (floor:3*k≤(7*t+3*a)*b)
    (extra:k%2≠b%2 → 3*(k+1)≤(7*t+3*a)*b) : k≤capacity g b := by
  have div : g/3=t := by omega
  have eq : (7*t+3*a)*b+2*(b*t)=3*(b*g) := by rw [len];ring
  have po : (b*g)%2=b%2 := by rw [Nat.mul_mod,Nat.odd_iff.mp odd];simp
  unfold capacity
  rw [div]
  by_cases same:k%2=b%2
  · omega
  · have next := extra same
    omega
end Green51CutCapacity

#print axioms Green51CutCapacity.Feasible
#print axioms Green51CutCapacity.capacity
#print axioms Green51CutCapacity.budget_linear
#print axioms Green51CutCapacity.feasible_of_linear
#print axioms Green51CutCapacity.cut_rounding
