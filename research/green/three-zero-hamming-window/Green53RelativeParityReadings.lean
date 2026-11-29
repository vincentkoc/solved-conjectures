import Green53TupleParityAverages
import Green53ParityHistogramTests

/-! # The other bases read the coordinate columns of a chosen basis -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking
namespace Green53ThreeZeroHammingWindow
open scoped Classical
local notation "F" => ZMod 2

def relative_samples {k n : ℕ} (i : Fin (k+1)) (b : Fin (k+1)→Frame n) :
    Frame n × (Fin n→Fin k→Cube n) :=
  (b i,fun j l => b (i.succAbove l) (column (b i) j))

theorem relative_injective {k n : ℕ} (i : Fin (k+1)) : Function.Injective (relative_samples (n:=n) i) := by
  intro b b' h
  have base : b i=b' i := congrArg Prod.fst h
  have same (j : Fin n) (l : Fin k) :
      b (i.succAbove l) (column (b i) j)=b' (i.succAbove l) (column (b' i) j) :=
    congrFun (congrFun (congrArg Prod.snd h) j) l
  funext r
  by_cases eqn : r=i
  · simpa [eqn] using base
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq eqn
  let g := (b i).symm.trans (b (i.succAbove l))
  let g' := (b' i).symm.trans (b' (i.succAbove l))
  have id : g.symm=g'.symm := sample_injective n (funext fun j => by simpa [column,g,g'] using same j l)
  have f := congrArg LinearEquiv.symm id
  have maps : g=g' := by simpa using f
  apply LinearEquiv.ext
  intro x
  simpa [g,g',base] using LinearEquiv.congr_fun maps (b i x)

def parity_labels {n k : ℕ} : (Fin k→Cube n) →ₗ[F] Cube k :=
  LinearMap.pi fun l => (parity_form n).comp (LinearMap.proj l)

theorem survivors_histogram {k n : ℕ} (b : Fin (k+1)→Frame n) (i : Fin (k+1)) :
    ∃ a : Cube k,(survivors b i).card ≤ occupancy (fun j => parity_labels ((relative_samples i b).2 j)) a := by
  classical
  let a : Cube k := fun l => parity_form n (b (i.succAbove l) ((b i).symm 1))
  refine ⟨a,card_le_card ?_⟩
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _,funext fun l => ?_⟩
  have zero := congrFun (mem_filter.mp hj).2 (i.succAbove l)
  change parity_form n (b (i.succAbove l) ((b i).symm (1+unit_word j)))=0 at zero
  simp only [map_add] at zero
  change parity_form n (b (i.succAbove l) ((b i).symm (unit_word j)))=_
  change _=parity_form n (b (i.succAbove l) ((b i).symm 1))
  exact (show ∀ a c : F,a+c=0 → c=a from by decide) _ _ zero

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.relative_samples
#print axioms Green53ThreeZeroHammingWindow.relative_injective
#print axioms Green53ThreeZeroHammingWindow.parity_labels
#print axioms Green53ThreeZeroHammingWindow.survivors_histogram
