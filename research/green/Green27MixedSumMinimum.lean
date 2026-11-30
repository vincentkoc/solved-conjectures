import Green28PrimeCyclic

namespace Green27MixedSumMinimum

open Finset

/-- A uniquely represented mixed sum distinguishes the two designated supports. -/
def Unique {G : Type*} [Add G] (B C : Finset G) : Prop :=
  ∃ b ∈ B, ∃ c ∈ C, ∀ u ∈ B, ∀ v ∈ C, u+v=b+c → u=b ∧ v=c

/-- An integer model on the union of the two fibres has a unique mixed minimum. -/
theorem of_model {G : Type*} [AddCommGroup G] [DecidableEq G] {B C : Finset G}
    (hb : B.Nonempty) (hc : C.Nonempty) (r : G → ℤ)
    (inj : Set.InjOn r ↑(B ∪ C))
    (relations : ∀ b ∈ B, ∀ c ∈ C, ∀ u ∈ B, ∀ v ∈ C,
      u+v=b+c → r u+r v=r b+r c) : Unique B C := by
  obtain ⟨b,bb,ble⟩ := B.exists_min_image r hb
  obtain ⟨c,cc,cle⟩ := C.exists_min_image r hc
  refine ⟨b,bb,c,cc,?_⟩
  intro u hu v hv eq
  have := relations b bb c cc u hu v hv eq
  have := ble u hu
  have := cle v hv
  exact ⟨inj (mem_union_left _ hu) (mem_union_left _ bb) (by omega),
    inj (mem_union_right _ hv) (mem_union_right _ cc) (by omega)⟩

/-- Prime-cycle rectification gives a mixed unique sum whenever the two
supports together are below the five-bin threshold. -/
theorem small {p : ℕ} [Fact p.Prime] (B C : Finset (ZMod p))
    (hb : B.Nonempty) (hc : C.Nonempty) (size : 5^(B∪C).card < p) :
    Unique B C := by
  classical
  let S := B ∪ C
  let e : S ≃ Fin S.card := S.equivFin
  let x (i : Fin S.card) : ZMod p := (e.symm i).val
  obtain ⟨w,model,_,_,_,_⟩ := Green28PrimeCyclic.rectify size x
  let r (a : ZMod p) := if h : a ∈ S then w (e ⟨a,h⟩) else 0
  have repr {a : ZMod p} (ha : a ∈ S) : r a = w (e ⟨a,ha⟩) := dif_pos ha
  have coord {a : ZMod p} (ha : a ∈ S) : x (e ⟨a,ha⟩) = a := by simp [x]
  apply of_model hb hc r
  · intro a ha b hbb eq
    rw [repr ha,repr hbb] at eq
    have q := (model (e ⟨a,ha⟩) (e ⟨a,ha⟩) (e ⟨b,hbb⟩) (e ⟨a,ha⟩)).mpr
      (congrArg (fun n : ℤ => n + w (e ⟨a,ha⟩)) eq)
    simpa only [coord,add_left_inj] using q
  · intro b hB c hC u hu v hv eq
    have bS : b ∈ S := mem_union_left _ hB
    have cS : c ∈ S := mem_union_right _ hC
    have uS : u ∈ S := mem_union_left _ hu
    have vS : v ∈ S := mem_union_right _ hv
    rw [repr uS,repr vS,repr bS,repr cS]
    apply (model _ _ _ _).mp
    simpa only [coord] using eq

end Green27MixedSumMinimum

#print axioms Green27MixedSumMinimum.Unique
#print axioms Green27MixedSumMinimum.of_model
#print axioms Green27MixedSumMinimum.small
