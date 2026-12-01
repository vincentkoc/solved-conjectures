import FernandesGenerationCriterion

/-! In equal degrees, a compatible generating pair fails exactly on an automorphism graph. -/

set_option pp.fullNames true

namespace Arxiv.«2605.12342».GeneratingPairs

open Equiv.Perm Subgroup

theorem aut_sign {n : ℕ} (e : Sym n ≃* Sym n) (x : Sym n) : sign (e x)=sign x := by
  have ha : (alternatingGroup (Fin n)).comap e.toMonoidHom=alternatingGroup (Fin n) :=
    Subgroup.Characteristic.fixed (inferInstance : (alternatingGroup (Fin n)).Characteristic) e
  have eq : sign (e x)=1 ↔ sign x=1 := by
    change x∈(alternatingGroup (Fin n)).comap e.toMonoidHom ↔ x∈alternatingGroup (Fin n)
    rw [ha]
  rcases Int.units_eq_one_or (sign (e x)) with h|h
  · exact h.trans (eq.mp h).symm
  · rcases Int.units_eq_one_or (sign x) with h₂|h₂
    · exact (eq.mpr h₂).trans h₂.symm
    · exact h.trans h₂.symm

theorem aut_ext_pair {G : Type*} [Group G] {a b : G} (h : generates a b)
    {e f : G ≃* G} (ha : e a=f a) (hb : e b=f b) : e=f := by
  apply MulEquiv.ext
  have he : e.toMonoidHom=f.toMonoidHom := MonoidHom.eq_of_eqOn_dense h (by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl|h₂
    · exact ha
    · exact (Set.mem_singleton_iff.mp h₂) ▸ hb)
  exact fun x => DFunLike.congr_fun he x

theorem graph_proper {n : ℕ} (hn : 3≤n) (e : Sym n ≃* Sym n) :
    ¬gammaSubgroup n n≤e.toMonoidHom.graph := by
  let _ : Nontrivial (alternatingGroup (Fin n)) :=
    alternatingGroup.nontrivial_of_three_le_card (by simpa using hn)
  obtain ⟨a,ha⟩ := exists_ne (1:alternatingGroup (Fin n))
  intro h
  have hone : ((1:Sym n),a.val) ∈ gammaSubgroup n n := (mem_equal_sign _).mpr
    ((map_one sign).trans (show sign a.val=1 from a.property).symm)
  have he : e 1=a.val := h hone
  rw [map_one] at he
  exact ha (Subtype.ext he.symm)

theorem on_graph_fails {n : ℕ} (hn : 3≤n) {x y : gammaSubgroup n n} {e : Sym n ≃* Sym n}
    (hx : e x.val.1=x.val.2) (hy : e y.val.1=y.val.2) : ¬generates x y := by
  intro h
  apply graph_proper hn e
  rw [← (gen_in_subgroup _ x y).mp h]
  apply (closure_le _).mpr
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl|h₂
  · exact hx
  · exact (Set.mem_singleton_iff.mp h₂) ▸ hy

theorem diagonal_obstruction {n : ℕ} (hn : 5≤n) {x y : gammaSubgroup n n}
    (h₁ : generates x.val.1 y.val.1) (h₂ : generates x.val.2 y.val.2) :
    ¬generates x y ↔ ∃! e : Sym n ≃* Sym n, e x.val.1=x.val.2 ∧ e y.val.1=y.val.2 := by
  refine ⟨fun h => ?_,fun ⟨e,he,_⟩ => on_graph_fails (by omega) he.1 he.2⟩
  let I := closure ({x.val,y.val}:Set (Sym n × Sym n))
  have hi : I≤gammaSubgroup n n := (closure_le _).mpr (by
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl|h₂
    · exact x.property
    · exact (Set.mem_singleton_iff.mp h₂) ▸ y.property)
  have hx := (onto_closure (MonoidHom.fst (Sym n) (Sym n)) x.val y.val).mpr h₁
  have hy := (onto_closure (MonoidHom.snd (Sym n) (Sym n)) x.val y.val).mpr h₂
  obtain ⟨e,he⟩ := proper_is_graph hn I hi hx hy (fun hI => h ((gen_in_subgroup _ x y).mpr hI))
  have h₃ : x.val∈I := subset_closure (by simp)
  have h₄ : y.val∈I := subset_closure (by simp)
  rw [he] at h₃ h₄
  change e x.val.1=x.val.2 at h₃
  change e y.val.1=y.val.2 at h₄
  exact ⟨e,⟨h₃,h₄⟩,fun f hf => aut_ext_pair h₁ (hf.1.trans h₃.symm) (hf.2.trans h₄.symm)⟩

#print axioms Arxiv.«2605.12342».GeneratingPairs.aut_sign
#print axioms Arxiv.«2605.12342».GeneratingPairs.diagonal_obstruction

end Arxiv.«2605.12342».GeneratingPairs
