import Mathlib

/-! # Encoding an arbitrary set with small triple difference using Ruzsa's covering lemma -/

open Finset
open scoped Pointwise Classical

namespace Green39TripleContainers

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem sum_le_triple (T U : Finset G) (inc : U⊆T) (hn : T.Nonempty) :
    (T+U).card ≤ ((T+T)-T).card := by
  obtain ⟨t,ht⟩ := hn
  apply card_le_card_of_injOn (fun x => x-t)
  · intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    exact mem_sub.mpr ⟨a+b,mem_add.mpr ⟨a,ha,b,inc hb,rfl⟩,t,ht,rfl⟩
  · intro a _ b _ eq
    exact sub_left_inj.mp eq

theorem encode (T : Finset G) {s h : ℕ} (sp : 0<s) (fit : s≤T.card)
    (size : ((T+T)-T).card ≤ h*s) :
    ∃ U ⊆ T, ∃ X ⊆ T, U.card=s ∧ X.card≤h ∧ T ⊆ X+(U-U) ∧ X+(U-U) ⊆ (T+T)-T := by
  obtain ⟨U,sub,uc⟩ := exists_subset_card_eq fit
  have pos : U.Nonempty := card_pos.mp (by omega)
  have sum := (sum_le_triple T U sub (pos.mono sub)).trans size
  have bound : ((T+U).card:ℝ) ≤ (h:ℝ)*U.card := by rw [uc];exact_mod_cast sum
  obtain ⟨X,xsub,xc,cover⟩ := ruzsa_covering_add pos bound
  refine ⟨U,sub,X,xsub,uc,by exact_mod_cast xc,cover,?_⟩
  intro z hz
  obtain ⟨x,hx,v,hv,rfl⟩ := mem_add.mp hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hv
  exact mem_sub.mpr ⟨x+a,mem_add.mpr ⟨x,xsub hx,a,sub ha,rfl⟩,b,sub hb,by abel⟩

#print axioms sum_le_triple
#print axioms encode

end Green39TripleContainers
