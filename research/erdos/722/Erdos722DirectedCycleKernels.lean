import Erdos722LocalLatinSubgroupCensus
import Erdos722BinaryPointPairBlock

/-! # Local two-site kernels from the order-three automorphism of the four-point fibre -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint IndexTwoMotions

def cycle : Fibre →+ Fibre where
  toFun x := (x.2,x.1+x.2)
  map_zero' := by decide
  map_add' _ _ := by
    apply Prod.ext
    · rfl
    · dsimp; abel

def cyclePair (i j : Fin 4) := coordinate i+cycle.comp (coordinate j)

def rawCycle (i j : Fin 4) : CharCode×CharCode :=
  let P := cyclePair i j
  (pack (mask ((AddMonoidHom.fst _ _).comp P)),pack (mask ((AddMonoidHom.snd _ _).comp P)))

theorem cycle_matrix (i j : Fin 4) : matrix (rawCycle i j).1 (rawCycle i j).2=cyclePair i j := by
  simp only [rawCycle,matrix,unpack_pack,form_mask]
  rfl

/-- The two least nonzero mask codes for each directed choice of distinct sites. -/
def cycleCodes (i j : Fin 4) : CharCode×CharCode :=
  ![![(0,0),(7,9),(19,33),(22,43)],![(6,11),(0,0),(28,36),(25,46)],
    ![(18,35),(24,44),(0,0),(31,37)],![(23,41),(29,38),(26,47),(0,0)]] i j

theorem canonical_cycle : ∀ i j : Fin 4,i≠j →
    let p := rawCycle i j
    p.1≠0 ∧ p.2≠0 ∧ p.1≠p.2 ∧
    cycleCodes i j=(firstCode p.1 p.2,secondCode p.1 p.2) := by decide +kernel

theorem cycle_membership : ∀ i j : Fin 4,i≠j → let m := cycleCodes i j
    ordered m.1 m.2 ∧ allowed m.1 m.2≠0 := by decide +kernel

theorem cycle_kernel {i j : Fin 4} (ne : i≠j) :
    localKernel (cycleCodes i j)=(cyclePair i j).ker := by
  obtain ⟨an,bn,ab,norm⟩ := canonical_cycle i j ne
  let p := rawCycle i j
  have sur := (matrix_onto p.1 p.2).mpr ⟨an,bn,ab⟩
  have cn := (cycle_membership i j ne).1
  have direct := code_normalized p.1 p.2 an bn ab
  have matchCodes (z) : codeMember p.1 p.2 z ↔ codeMember (cycleCodes i j).1 (cycleCodes i j).2 z := by
    rw [norm]
    exact direct z
  have eq := (kernel_iff_triple sur (ordered_onto cn)).mpr matchCodes
  exact eq.symm.trans (congrArg AddMonoidHom.ker (cycle_matrix i j))

#print axioms cycle_kernel
end Erdos722.PlaneSpectrum
