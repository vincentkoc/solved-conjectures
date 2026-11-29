import Green51FanoGraphExamples

/-! # A sumset with one missing projective geometry -/

namespace Green51SecantExamples
open Finset Green53ParityThreshold Green51Nullity Green51FanoGraphs
open scoped Classical Pointwise
variable {K:Type*} [Field K] [Module F K] [Fintype K] [DecidableEq K]

theorem vertical_image (t:ℕ) : (graph (K:=K) t+graph t)ᶜ =
    (univ.erase (0:K)).image (vertical t) := by
  ext x
  obtain ⟨a,b,c⟩ := x
  rw [mem_compl,sum_iff,mem_image]
  constructor
  · intro h
    push Not at h
    exact ⟨c,mem_erase.mpr ⟨h.2.2,mem_univ _⟩,by rw [h.1,h.2.1];rfl⟩
  · rintro ⟨z,hz,e⟩
    obtain ⟨e1,e2,e3⟩ : 0=a ∧ 0=b ∧ z=c :=
      ⟨congrArg Prod.fst e,congrArg (fun v:Ambient K t => v.2.1) e,congrArg (fun v:Ambient K t => v.2.2) e⟩
    simp [←e1,←e2,←e3,(mem_erase.mp hz).1]

theorem graph_obstruction (t c:ℕ) (dim:Module.finrank F K=c+1) :
    let A:=graph (K:=K) t
    let D:=(A+A)ᶜ
    D.card+1=2^(c+1) ∧ rank D=c+1 ∧
      Fintype.card (Ambient K t)=2^(c+1)*A.card ∧
      ¬∃ L:Ambient K t →ₗ[F] (Fin c → F),∀ x∈D,L x≠0 := by
  classical
  let Vt := Ambient K t
  let D := (graph (K:=K) t+graph t)ᶜ
  let f := vertical (K:=K) t
  have inj : Function.Injective f := fun _ _ h => congrArg (fun z : Ambient K t => z.2.2) h
  have vs : Fintype.card K=2^(c+1) := by rw [Module.card_eq_pow_finrank (K:=F),dim,ZMod.card]
  have im : D=(univ.erase (0:K)).image f := vertical_image t
  have mem (z:K) (h:z≠0) : f z∈D := im ▸ mem_image_of_mem f (mem_erase.mpr ⟨h,mem_univ _⟩)
  have sp : Submodule.span F (D:Set (Ambient K t))=f.range := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro z hz
      obtain ⟨v,_,rfl⟩ := mem_image.mp (im ▸ hz)
      exact ⟨v,rfl⟩
    · rintro z ⟨v,rfl⟩
      by_cases e:v=0
      · simp [e]
      · exact Submodule.subset_span (mem v e)
  change D.card+1=_ ∧ rank D=_ ∧ _ ∧ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [im,card_image_of_injective _ inj]
    simpa [vs] using card_erase_add_one (s:=(univ:Finset K)) (mem_univ (0:K))
  · change Module.finrank F (Submodule.span F (D:Set (Ambient K t)))=_
    rw [sp,LinearMap.finrank_range_of_inj inj,dim]
  · simp only [Ambient,Fintype.card_prod,graph_card,vs];ring
  · rintro ⟨L,h⟩
    have one : Function.Injective (L.comp f) := (LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr (by
      intro z hz
      by_contra ne
      exact h _ (mem z ne) hz)))
    have le := Fintype.card_le_of_injective _ one
    simp only [vs,Fintype.card_fun,Fintype.card_fin,ZMod.card] at le
    have gt : 0<(2:ℕ)^c := by positivity
    rw [pow_succ] at le
    omega
end Green51SecantExamples

#print axioms Green51SecantExamples.vertical_image
#print axioms Green51SecantExamples.graph_obstruction
