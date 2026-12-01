import BinaryMatchingOriginalLabels

/-! Unlabelled matchings that realize a given difference list in the original indexing. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

variable {I V : Type*} [Fintype I] [Fintype V] [AddCommGroup V] [DecidableEq V]

def Witness (v : I → V) (f : Pairing V) : Prop :=
  ∃ e : I × Fin 2 ≃ V, fromLabels e = f ∧ ∀ i, e (i,0) + e (i,1) = v i

theorem direction_vertices (e : I × Fin 2 ≃ V) (v : I → V) (f : Pairing V)
    (he : ∀ i (j : Fin 2), e (i,j) + f.mate (e (i,j))=v i) (b : V) :
    Fintype.card {x // x+f.mate x=b} = 2*Fintype.card {i // v i=b} := by
  let q := e.subtypeEquiv (p:=fun z => v z.1=b) (q:=fun x => x+f.mate x=b) (fun z => by rw [he])
  have c := Fintype.card_congr (q.symm.trans (Equiv.prodSubtypeFstEquivSubtypeProd (α:=I) (β:=Fin 2) (p:=fun i => v i=b)))
  simpa [Fintype.card_prod,Nat.mul_comm] using c

def color (f : Pairing V) (x : Edge f) : V := x.val+f.mate x.val

theorem original_label_iff (v : I → V) (f : Pairing V) :
    Witness v f ↔ ∀ b, Fintype.card {x // x+f.mate x=b} = 2*Fintype.card {i // v i=b} := by
  constructor
  · rintro ⟨e,rfl,h⟩
    apply direction_vertices e v (fromLabels e)
    intro i j
    fin_cases j
    · exact (congrArg (e (i,0) + ·) (endpoints e i).1).trans (h i)
    · exact (congrArg (e (i,1) + ·) (endpoints e i).2).trans ((add_comm _ _).trans (h i))
  · intro counts
    have edge (b : V) := direction_vertices (edgeLabels f) (color f) f (fun i j => by
      fin_cases j
      · rfl
      · change f.mate i.val + f.mate (f.mate i.val) = i.val + f.mate i.val
        rw [f.back,add_comm]) b
    have fibers (b : V) : Fintype.card {i // v i=b} = Fintype.card {x // color f x=b} := by
      have a := counts b
      have c := edge b
      omega
    let q := reindexByFibers v (color f) fibers
    let e := (q.prodCongr (Equiv.refl (Fin 2))).trans (edgeLabels f)
    refine ⟨e,?_,fun i => reindex_label v (color f) fibers i⟩
    apply Pairing.ext
    funext z
    obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective z
    fin_cases j
    · exact (endpoints e i).1
    · exact (endpoints e i).2.trans (f.back (q i).val).symm

#print axioms Arxiv.«2607.08630».ProfileCounts.direction_vertices
#print axioms Arxiv.«2607.08630».ProfileCounts.original_label_iff

end Arxiv.«2607.08630».ProfileCounts
