import Green51SubdividedFano
import Green51OddWordPaths
import Green51EightWordBound
import Green51RetractionCuts

/-! # Projective target bounds from eight base vertices -/

namespace Green51OddSubdivision
open Finset Green53ParityThreshold Green51RetractionBoundary
open scoped Classical
variable {I : Type*} [Fintype I]

theorem word_bound (s b : ℕ) (word : G s → I → F)
    (one : ∀ x q, hammingDist (word (x+edge s q)) (fun i => 1+word x i) ≤ b) :
    3*Fintype.card I ≤ 7*((2*s+1)*b) := by
  classical
  apply Green51OddWordPaths.plotkin (X:=V) (by decide) (fun x => word (x,0)) _
  intro x y ne
  have xy : x+y ≠ 0 := fun z => ne (add_right_cancel (z.trans (ZModModule.add_self y).symm))
  let j : J := ⟨x+y,mem_erase.mpr ⟨xy,mem_univ _⟩⟩
  let P := ({j}:Finset J) ×ˢ (univ : Finset (Option (Fin (2*s))))
  have len : P.card=2*s+1 := by simp [P,card_product,Fintype.card_option]
  have sumP : (∑ q∈P,edge s q)=(x+y,0) := by
    have eq := block_sum (fun j:J => (j:V)) (2*s) {j}
    change (∑ q∈{j} ×ˢ univ, direction (fun d:J => (d:V)) (2*s) q)=((j:V),0)
    simpa only [sum_singleton] using eq
  have h := Green51OddWordPaths.walk_budget b word (edge s) one P ((x,0) : G s)
  rw [sumP,len] at h
  have a : ((x,0):G s)+(x+y,0)=(y,0) := by apply Prod.ext <;> simp [←add_assoc,ZModModule.add_self]
  have parity : ((2*s+1:ℕ):F)=1 := by push_cast; rw [show (2:F)=0 by decide,zero_mul,zero_add]
  rw [a,parity,Green51OddWordPaths.one_errors] at h
  simpa [eq_comm] using h

theorem target_bound (s : ℕ) (word : G s → I → F)
    (one : ∀ x q, hammingDist (word (x+edge s q)) (fun i => 1+word x i) ≤ 1) :
    3*Fintype.card I ≤ 7*(2*s+1) := by
  simpa using word_bound s 1 word one

theorem no_folded_map (s:ℕ) :
    ¬∃ f : G s → G s, ∀ x y, x+y∈D s → f x+f y∈C s := by
  classical
  rintro ⟨f,hom⟩
  obtain ⟨cuts,hits⟩ := Green51DirectionRetraction.cuts
    (D:=C s) (C:=C s) (show Green51GirthFrame.ShortestOddCircuit (C s) (C s) from
      ⟨fun _ h => h,(shortest s).2.1,(shortest s).2.2.1,fun R sub odd z =>
        (shortest s).2.2.2 R (sub.trans (shortest s).1) odd z⟩) (by
          apply Green51ShortRelationCode.at_most_eight
          obtain ⟨p,hp⟩ := card_pos.mp (show 0<(C s).card by rw [(metrics s).2.1];omega)
          have ind := Green51GirthFrame.independent_erase (shortest s) hp
          have lb := finrank_span_eq_card ind
          let B := (C s).erase p
          have inc : (B:Set (G s)) ⊆ (C s:Set (G s)) := fun _ h => (mem_erase.mp h).2
          have mono := Submodule.finrank_mono (Submodule.span_mono inc : Submodule.span F (B:Set (G s)) ≤ _)
          have rk : Module.finrank F (Submodule.span F (B:Set (G s))) = B.card := by
            change Module.finrank F (Submodule.span F (Set.range (fun t:B => (t:G s)))) = Fintype.card B at lb
            have re : Set.range (fun t : B => (t:G s)) = (B:Set (G s)) := by
              ext x
              exact ⟨fun ⟨i,h⟩ => h ▸ i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
            rwa [re,Fintype.card_coe] at lb
          rw [rk] at mono
          change ((C s).erase p).card ≤ Module.finrank F (Submodule.span F (C s : Set (G s))) at mono
          rw [card_erase_of_mem hp] at mono
          omega)
  let w (x:G s) (i:C s) := cuts i (f x)
  have bound := target_bound s w (by
    intro x q
    rw [Green51OddWordPaths.one_errors]
    have inD : x+(x+edge s q)∈D s := by
      rw [←add_assoc,ZModModule.add_self,zero_add];exact mem_map.mpr ⟨q,mem_univ _,rfl⟩
    have h := hits _ (hom x _ inD)
    have bits : ∀ a b:F, a+b=0 ↔ b=a := by decide
    simpa [w,map_add,bits] using le_of_eq h)
  rw [Fintype.card_coe,(metrics s).2.1] at bound
  omega
end Green51OddSubdivision

#print axioms Green51OddSubdivision.word_bound
#print axioms Green51OddSubdivision.target_bound
#print axioms Green51OddSubdivision.no_folded_map
