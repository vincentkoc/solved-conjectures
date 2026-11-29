import Green51MinimumDirectionSupports
import Green51OddRelationPartitions
import Green51ProjectiveShortening

/-! # Projective cube targets under a four-relation budget -/

namespace Green51FourCuts
open Finset Green51AffineRows Green51DirectionColumns Green51GirthFrame Green53ParityThreshold
open Green51ProjectiveWords
open scoped Classical
variable {G:Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

theorem direction_cuts {D C:Finset G} (h:ShortestOddCircuit D C)
    (budget:D.card≤Green51Nullity.rank D+4) :
    ∃ k:ℕ,k%2=1 ∧ C.card≤k+2*((C.card/3+2)/3) ∧
      ∃ cut:Fin k → G →ₗ[F] F,∀ d∈D,∃! j,cut j d=0 := by
  classical
  let v (d:D) := (d:G)
  let K := (matrix v).ker
  have eq := Green51Nullity.dimension D
  have dim : Module.finrank F K≤4 := by change Module.finrank F (matrix (fun d:D => (d:G))).ker≤4;omega
  obtain ⟨u,po,sc,sm⟩ := smallest_row h
  obtain ⟨k,ko,lower,P,agree,unique⟩ := partition_kernel K dim u po (fun x hx => sc.le.trans (sm x hx))
  obtain ⟨cuts,rule⟩ := Classical.axiomOfChoice (fun j => refit v (P j) (agree j))
  refine ⟨k,ko,sc ▸ lower,cuts,fun d hd => ?_⟩
  let i:D := ⟨d,hd⟩
  obtain ⟨j,hj,alone⟩ := unique i
  have exactly (a:Fin k) : cuts a d=0 ↔ i∈P a := by
    change cuts a (v i)=0 ↔ _
    rw [rule]
    by_cases e:i∈P a <;> simp [e]
  exact ⟨j,(exactly j).2 hj,fun l hl => alone l ((exactly l).1 hl)⟩

theorem linear_projective {D:Finset G} {k:ℕ} (ko:k%2=1)
    (cut:Fin k → G →ₗ[F] F) (one:∀ d∈D,∃! j,cut j d=0) :
    ∃ L:G →ₗ[F] X (k/2),∀ d∈D,∃ j,L d=step (k/2) j := by
  classical
  let m := k/2
  have size : Fintype.card (Option (Fin (2*m)))=Fintype.card (Fin k) := by
    simp only [Fintype.card_option,Fintype.card_fin];dsimp [m];omega
  let e := Fintype.equivOfCardEq size
  let L : G →ₗ[F] X m := LinearMap.pi (fun i => cut (e (some i))+cut (e none))
  refine ⟨L,fun d hd => ?_⟩
  obtain ⟨j,zero,only⟩ := one d hd
  let target := e.symm j
  have value (i) : cut (e i) d=if target=i then 0 else 1 := by
    by_cases pick:target=i
    · subst i;simpa [target] using zero
    · have ne : cut (e i) d≠0 := by
        intro h
        exact pick (e.injective ((e.apply_symm_apply j).trans (only _ h).symm))
      simpa [pick] using (show ∀ x:F,x=0 ∨ x=1 by decide) (cut (e i) d) |>.resolve_left ne
  have f : (fun i => cut (e i) d)=(fun i => if target=i then (0:F) else 1) := funext value
  refine ⟨target,?_⟩
  change decode (fun i => cut (e i) d)=step m target
  rw [f,decode_missing]

theorem folded_target {D C:Finset G} (h:ShortestOddCircuit D C) (budget:D.card≤Green51Nullity.rank D+4) :
    ∃ m:ℕ,C.card≤2*m+1+2*((C.card/3+2)/3) ∧
      ∃ L:G →ₗ[F] X m,∀ d∈D,∃ j,L d=step m j := by
  obtain ⟨k,ko,lower,cut,one⟩ := direction_cuts h budget
  exact ⟨k/2,by omega,linear_projective ko cut one⟩

theorem all_smaller {D C:Finset G} (h:ShortestOddCircuit D C) (budget:D.card≤Green51Nullity.rank D+4)
    {l:ℕ} (width:2*l+1+2*((C.card/3+2)/3)≤C.card) : MapsTo (fun d:D => (d:G)) l := by
  obtain ⟨m,lo,L,step⟩ := folded_target h budget
  apply downward _ (show l ≤ m by omega)
  exact ⟨L,fun x d => by obtain ⟨i,hi⟩ := step d d.property;exact ⟨i,by rw [map_add,hi]⟩⟩
end Green51FourCuts

#print axioms Green51FourCuts.direction_cuts
#print axioms Green51FourCuts.linear_projective
#print axioms Green51FourCuts.folded_target
#print axioms Green51FourCuts.all_smaller
