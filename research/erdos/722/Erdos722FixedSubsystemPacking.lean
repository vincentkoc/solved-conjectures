import Erdos722RootedPackingStep
import Erdos722RefinementOrbitCover

/-! Isomorphic Steiner systems with pairwise intersection exactly the same
prescribed subsystem. All witnessing permutations fix its points individually. -/
namespace Erdos722.SubsystemPacking
open Finset Equiv RefinementPacking
noncomputable section
variable {v t k : ℕ}
abbrev DesignFamily (v : ℕ) := Finset (Finset (Fin v))

def inside (D : DesignFamily v) (U : Finset (Fin v)) := D.filter (·⊆U)

structure RootedPacking (D : DesignFamily v) (U : Finset (Fin v)) (W : Finset (DesignFamily v))
    (t k : ℕ) : Prop where
  original : D∈W
  designs : ∀ H∈W,H.IsBlockDesign t k
  labelled : ∀ H∈W, ∃ g : Perm (Fin v),(∀ x∈U,g x=x) ∧ relabel g D=H
  exact_inter : ∀ H∈W,∀ J∈W,H≠J → H∩J=inside D U

private theorem image_fixed {U A : Finset (Fin v)} {g : Perm (Fin v)} (fixed : ∀ x∈U,g x=x)
    (inc : A⊆U) : A.map g.toEmbedding=A := by
  rw [map_eq_image]
  exact (image_congr (g:=id) fun x hx => fixed x (inc hx)).trans image_id

private theorem core_subset {U : Finset (Fin v)} {g : Perm (Fin v)} (fixed : ∀ x∈U,g x=x)
    (D : DesignFamily v) : inside D U ⊆ relabel g D := by
  intro A h
  obtain ⟨hA,sub⟩ := mem_filter.mp h
  exact mem_map.mpr ⟨A,hA,image_fixed fixed sub⟩

private theorem intersection {U : Finset (Fin v)} {g : Perm (Fin v)} (fixed : ∀ x∈U,g x=x)
    {D H : DesignFamily v} (inc : inside D U⊆H)
    (avoid : ∀ A∈D, ¬A⊆U → A.map g.toEmbedding∉H) :
    relabel g D∩H=inside D U := by
  apply Subset.antisymm _ (subset_inter (core_subset fixed D) inc)
  intro C h
  obtain ⟨gC,inH⟩ := mem_inter.mp h
  obtain ⟨A,hA,eq⟩ := mem_map.mp gC
  change A.map g.toEmbedding=C at eq
  have sub : A⊆U := by
    by_contra out
    exact avoid A hA out (eq ▸ inH)
  rw [image_fixed fixed sub] at eq
  exact eq ▸ mem_filter.mpr ⟨hA,sub⟩

/-- A finite packing of pairwise distinct labelled designs sharing the exact
prescribed core. The hypothesis for the final insertion suffices for all steps. -/
theorem fixed_subsystem_packing {D : DesignFamily v} (design : D.IsBlockDesign t k)
    (tk : t≤k) (U : Finset (Fin v)) (closed : ∀ A∈D, ¬A⊆U → (A∩U).card<t)
    (external : ∃ A∈D, ¬A⊆U) (small : ∀ r<t,2*(((v-U.card).choose (k-r):ℝ))⁻¹<1)
    (m : ℕ) (budget : 8*k*(m*incidenceCharge v U.card t k)≤1) :
    ∃ W : Finset (DesignFamily v), W.card=m+1 ∧ RootedPacking D U W t k := by
  classical
  induction m with
  | zero =>
    refine ⟨{D},by simp,⟨by simp,?_,?_,?_⟩⟩
    · simpa using design
    · simpa using (show ∃ g : Perm (Fin v),(∀ x∈U,g x=x) ∧ relabel g D=D from
        ⟨1,by simp,by
          have eq : (1 : Perm (Fin v)).finsetCongr=Equiv.refl _ := by
            ext A x
            simp
            rfl
          simp [relabel,eq]⟩)
    · simp
  | succ n ih =>
    have nn : 0 ≤ incidenceCharge v U.card t k := by unfold incidenceCharge; positivity
    have limit : 8*k*((n:ℝ)*incidenceCharge v U.card t k)≤1 := by
      apply le_trans _ budget
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ n) nn) (by positivity)
    obtain ⟨W,card,P⟩ := ih limit
    let e : W ≃ Fin (n+1) := Fintype.equivFinOfCardEq (by simpa using card)
    let K (j : Fin (n+1)) := (e.symm j).val
    obtain ⟨g,fix,avoid⟩ := extend_avoiding_list design K (fun j => P.designs _ (e.symm j).property)
      tk U closed small budget
    have avoids (H) (hH : H∈W) (A) (hA : A∈D) (out : ¬A⊆U) : A.map g.toEmbedding∉H := by
      simpa only [K,symm_apply_apply] using avoid (e ⟨H,hH⟩) A hA out
    have fresh : relabel g D∉W := by
      intro member
      obtain ⟨A,inD,out⟩ := external
      exact avoids _ member A inD out (mem_map.mpr ⟨A,inD,rfl⟩)
    have inter (H) (mem : H∈W) : relabel g D∩H=inside D U := by
      obtain ⟨f,hf,rfl⟩ := P.labelled H mem
      exact intersection fix (core_subset hf D) (avoids _ mem)
    refine ⟨insert (relabel g D) W,by rw [card_insert_of_notMem fresh,card],?_,?_,?_,?_⟩
    · exact mem_insert_of_mem P.original
    · intro H mem
      rcases mem_insert.mp mem with rfl|old
      · exact relabel_design design g
      · exact P.designs _ old
    · intro H mem
      rcases mem_insert.mp mem with rfl|old
      · exact ⟨g,fix,rfl⟩
      · exact P.labelled _ old
    · intro H hH J hJ ne
      rcases mem_insert.mp hH with rfl|oldH
      · exact inter J ((mem_insert.mp hJ).resolve_left ne.symm)
      · rcases mem_insert.mp hJ with rfl|oldJ
        · rw [inter_comm,inter _ oldH]
        · exact P.exact_inter _ oldH _ oldJ ne

#print axioms fixed_subsystem_packing
end
end Erdos722.SubsystemPacking
