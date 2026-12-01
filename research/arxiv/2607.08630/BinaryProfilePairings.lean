import FormalConjectures.Arxiv.«2607.08630».BalisterGyoriSchelp

/-! Perfect matchings as fixed-point-free involutions, with the original labelled endpoints. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

@[ext] structure Pairing (V : Type*) where
  mate : V → V
  back : Function.Involutive mate
  free : ∀ x, mate x ≠ x

instance {V : Type*} [Finite V] : Finite (Pairing V) :=
  Finite.of_injective Pairing.mate (fun _ _ h => Pairing.ext h)

noncomputable instance {V : Type*} [Finite V] : Fintype (Pairing V) := Fintype.ofFinite _

def fromLabels {I V : Type*} (e : I × Fin 2 ≃ V) : Pairing V where
  mate x := e ((e.symm x).1, 1-(e.symm x).2)
  back x := by
    obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective x
    fin_cases b <;> simp
  free x := by
    obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective x
    fin_cases b <;> simp

theorem endpoints {I V : Type*} (e : I × Fin 2 ≃ V) (i : I) :
    (fromLabels e).mate (e (i,0)) = e (i,1) ∧ (fromLabels e).mate (e (i,1)) = e (i,0) := by
  simp [fromLabels]

def productPairing {I V : Type*} (f : I → Pairing V) : Pairing (V × I) where
  mate x := ((f x.2).mate x.1,x.2)
  back x := by simp [(f x.2).back x.1]
  free x h := (f x.2).free x.1 (congrArg Prod.fst h)

def fiberPairing {I V : Type*} (f : Pairing (V × I)) (h : ∀ x, (f.mate x).2=x.2) (i : I) :
    Pairing V where
  mate v := (f.mate (v,i)).1
  back v := by
    have hi : ((f.mate (v,i)).1,i) = f.mate (v,i) := Prod.ext rfl (h (v,i)).symm
    change (f.mate ((f.mate (v,i)).1,i)).1=v
    rw [hi,f.back]
  free v he := f.free (v,i) (Prod.ext he (h _))

def fiberEquiv (I V : Type*) :
    (I → Pairing V) ≃ {f : Pairing (V × I) // ∀ x, (f.mate x).2=x.2} where
  toFun f := ⟨productPairing f,fun _ => rfl⟩
  invFun f := fiberPairing f.1 f.2
  left_inv _ := rfl
  right_inv f := by
    apply Subtype.ext
    apply Pairing.ext
    funext x
    exact Prod.ext rfl (f.2 x).symm

#print axioms Arxiv.«2607.08630».ProfileCounts.fromLabels
#print axioms Arxiv.«2607.08630».ProfileCounts.endpoints
#print axioms Arxiv.«2607.08630».ProfileCounts.fiberEquiv

end Arxiv.«2607.08630».ProfileCounts
