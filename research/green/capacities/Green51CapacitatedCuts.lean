import Green51CapacitatedPartitions
import Green51MinimumDirectionSupports

/-! # Extending bounded-multiplicity partitions to linear cuts -/

namespace Green51FourCuts
open Finset Green51AffineRows Green51DirectionColumns Green51GirthFrame Green53ParityThreshold
open scoped Classical
variable {G:Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

theorem multiple_cuts {D C:Finset G} (h:ShortestOddCircuit D C)
    (budget:D.card≤Green51Nullity.rank D+4) (b:ℕ) :
    ∃ k:ℕ,b*C.card≤k+2*((b*(C.card/3)+2)/3) ∧
      ∃ cut:Fin k → G →ₗ[F] F,∀ d∈D,(univ.filter (fun j => cut j d=0)).card≤b := by
  classical
  let v (d:D) := (d:G)
  let K := (matrix v).ker
  have eq := Green51Nullity.dimension D
  have dim : Module.finrank F K≤4 := by change Module.finrank F (matrix (fun d:D => (d:G))).ker≤4;omega
  obtain ⟨u,po,sc,sm⟩ := smallest_row h
  obtain ⟨k,lower,P,agree,missed⟩ := scaled_partitions K dim u po (fun x hx => sc.le.trans (sm x hx)) b
  obtain ⟨cut,rule⟩ := Classical.axiomOfChoice (fun j => refit v (P j) (agree j))
  refine ⟨k,sc ▸ lower,cut,fun d hd => ?_⟩
  let i:D := ⟨d,hd⟩
  have hit (j:Fin k) : cut j d=0 ↔ i∈P j := by
    change cut j (v i)=0 ↔ _
    rw [rule]
    by_cases e:i∈P j <;> simp [e]
  simpa only [hit] using (show (univ.filter (fun j => i∈P j)).card≤b from missed i)

theorem three_misses {D C:Finset G} (h:ShortestOddCircuit D C)
    (budget:D.card≤Green51Nullity.rank D+4) :
    ∃ cut:Fin (3*C.card-2*(C.card/3)) → G →ₗ[F] F,
      ∀ d∈D,(univ.filter (fun j => cut j d=0)).card≤3 := by
  obtain ⟨k,lower,cut,good⟩ := multiple_cuts h budget 3
  let n := 3*C.card-2*(C.card/3)
  have le : n≤k := by dsimp [n];omega
  let e : Fin n ↪ Fin k := Fin.castLEEmb le
  refine ⟨fun i => cut (e i),fun d hd => ?_⟩
  let S := univ.filter (fun i => cut (e i) d=0)
  have sub : S.map e ⊆ univ.filter (fun j => cut j d=0) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  exact (card_map e).symm.le.trans ((card_le_card sub).trans (good d hd))

end Green51FourCuts

#print axioms Green51FourCuts.multiple_cuts
#print axioms Green51FourCuts.three_misses
