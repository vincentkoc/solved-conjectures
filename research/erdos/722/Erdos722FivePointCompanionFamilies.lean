import Erdos722SixLocalCompanions
import Erdos722ProjectiveSublines
import Erdos722OneBlockPerCarrier
import Erdos722CompanionTupleCount

/-! Six further five-point Steiner systems with exactly the prescribed common
blocks relative to a reference and to each other. -/
namespace Erdos722.FivePointSharing
open Finset BlockRefinements FiveIntersectionSpectrum
noncomputable section

theorem six_prescribed_intersections (d : ℕ) (hd : 0<d) :
    let v := 16^d+1
    ∃ (A : Finset (Finset (Fin v))) (F : Finset (Finset (Finset (Fin v)))),
      A.IsBlockDesign 3 17 ∧ F.Nonempty ∧
      (∀ H∈F,H.IsBlockDesign 3 5 ∧ H.card*10=v.choose 3) ∧
      (∀ H∈F, ∃ P⊆H, P.card*680=v.choose 3 ∧ ∀ C∈A,(P.filter (·⊆C)).card=1) ∧
      ∀ H∈F, ∀ P⊆H, (∀ C∈A,(P.filter (·⊆C)).card≤1) →
        ∀ S : Fin 6 → Finset (Finset (Fin v)), (∀ i,S i⊆P) →
          ∃ G : Fin 6 → Finset (Finset (Fin v)), (∀ i,G i∈F ∧ G i≠H) ∧ Function.Injective G ∧
            (∀ i,H∩G i=S i) ∧ ∀ i j,i≠j → G i∩G j=S i∩S j := by
  let v := 16^d+1
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨A,hA⟩ := Sublines.exists_prime_power_subline_design 2 4 d (by decide) hd
  change A.IsBlockDesign 3 17 at hA
  let M : Model (Fin v) 3 5 17 := ⟨A,hA,pattern,pattern_design,by decide⟩
  have sz : M.master.card*680=v.choose 3 := by
    simpa only [Fintype.card_fin,show (17:ℕ).choose 3=680 by decide] using design_size M.design
  have seedcard : M.pattern.card=68 := by
    have eq := design_size M.inner
    norm_num [Nat.choose] at eq
    omega
  have vm : 16^1≤16^d := Nat.pow_le_pow_right (by decide) hd
  have nz : 0<v.choose 3 := Nat.choose_pos (by dsimp [v];omega)
  have present : M.master.Nonempty := card_pos.mp (by omega)
  let F := (univ : Finset M.Word).image M.blocks
  refine ⟨A,F,hA,⟨_,mem_image_of_mem _ (mem_univ (fun _ => Equiv.refl _ : M.Word))⟩,?_,?_,?_⟩
  · intro H hH
    obtain ⟨u,_,rfl⟩ := mem_image.mp hH
    refine ⟨M.ordinary u,?_⟩
    change (M.blocks u).card*10=v.choose 3
    rw [M.size,seedcard]
    omega
  · intro H hH
    obtain ⟨u,_,rfl⟩ := mem_image.mp hH
    obtain ⟨P,sub,card,one⟩ := M.one_per_carrier u (card_pos.mp (by rw [seedcard];decide))
    exact ⟨P,sub,card ▸ sz,fun C hC => one ⟨C,hC⟩⟩
  · intro H hH P subP thin S sub
    obtain ⟨u,_,rfl⟩ := mem_image.mp hH
    obtain ⟨w,anchor,pair⟩ := M.prescribe_companions u P subP (fun j => by
      apply (card_le_card ?_).trans (thin j.val j.property)
      intro C hC
      obtain ⟨hx,hp⟩ := mem_inter.mp hC
      exact mem_filter.mpr ⟨hp,((M.table_local j (u j)).1 C hx).1⟩) S sub
      (card_pos.mp (by rw [seedcard];decide)) six_companions
    have outside (z : M.Word) : ¬M.blocks z⊆P := by
      intro within
      obtain ⟨C,hC⟩ := present
      let j : M.master := ⟨C,hC⟩
      have inc : M.table j (z j)⊆P.filter (·⊆C) := fun B hB => mem_filter.mpr
        ⟨within (M.table_subset_word z j hB),((M.table_local j (z j)).1 B hB).1⟩
      have tooSmall := (card_le_card inc).trans (thin C hC)
      rw [M.table_card,seedcard] at tooSmall
      omega
    refine ⟨fun i => M.blocks (w i),?_,?_,anchor,pair⟩
    · intro i
      refine ⟨mem_image_of_mem _ (mem_univ _),?_⟩
      intro same
      change M.blocks (w i)=M.blocks u at same
      have eq := anchor i
      rw [same,inter_self] at eq
      exact outside u (eq ▸ sub i)
    · intro i j eq
      by_contra different
      have hit := pair i j different
      change M.blocks (w i)=M.blocks (w j) at eq
      rw [←eq,inter_self] at hit
      apply outside (w i)
      rw [hit]
      exact inter_subset_left.trans (sub i)

theorem exponentially_many_companions (d : ℕ) (hd : 0<d) :
    let v := 16^d+1
    ∃ (A : Finset (Finset (Fin v))) (F : Finset (Finset (Finset (Fin v)))),
      A.IsBlockDesign 3 17 ∧ F.Nonempty ∧
      (∀ H∈F,H.IsBlockDesign 3 5 ∧ H.card*10=v.choose 3) ∧
      ∀ H∈F, ∃ P⊆H, P.card*680=v.choose 3 ∧
        (∀ C∈A,(P.filter (·⊆C)).card=1) ∧
        2^(6*P.card) ≤ (MultiwayIntersections.companionTuples 6 F H P).card := by
  obtain ⟨A,F,hA,ne,valid,trans,real⟩ := six_prescribed_intersections d hd
  refine ⟨A,F,hA,ne,valid,?_⟩
  intro H hH
  obtain ⟨P,sub,sz,one⟩ := trans H hH
  exact ⟨P,sub,sz,one,MultiwayIntersections.count_companions sub
    (real H hH P sub (fun C hC => (one C hC).le))⟩

#print axioms exponentially_many_companions
#print axioms six_prescribed_intersections
end
end Erdos722.FivePointSharing
