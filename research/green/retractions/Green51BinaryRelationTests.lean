import Green51ShortRelationCode
import Green51SignatureTests

/-! # The relation count and its two even masks -/

namespace Green51ShortRelationCode
open Finset Green53ParityThreshold Green51GirthFrame Green51SignaturePacking
open scoped Classical symmDiff
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- Two even relations encode all three nonzero tests. -/
def mask (T U : Finset G) (x : G) : K := (if x ∈ T then 1 else 0, if x ∈ U then 1 else 0)

omit [Module F G] [AddCommGroup G] in
theorem cut_sets {D T U : Finset G} (ts : T ⊆ D) (us : U ⊆ D) :
    let R := fun u => D.filter (fun x => test u (mask T U x) = 1)
    R 0 = U ∧ R 1 = T ∧ R 2 = T ∆ U := by
  dsimp only
  have zero (x : G) : test 0 (mask T U x) = 1 ↔ x ∈ U := by
    by_cases h : x ∈ U <;> simp [test,mask,h]
  have one (x : G) : test 1 (mask T U x) = 1 ↔ x ∈ T := by
    by_cases h : x ∈ T <;> simp [test,mask,h]
  have two (x : G) : test 2 (mask T U x) = 1 ↔ x ∈ T ∆ U := by
    by_cases t : x ∈ T <;> by_cases u : x ∈ U <;> simp [test,mask,t,u,mem_symmDiff]
  constructor
  · ext x
    simp only [mem_filter,zero]
    exact ⟨And.right,fun h => ⟨us h,h⟩⟩
  constructor
  · ext x
    simp only [mem_filter,one]
    exact ⟨And.right,fun h => ⟨ts h,h⟩⟩
  · ext x
    simp only [mem_filter,two]
    exact ⟨And.right,fun h => ⟨(mem_symmDiff.mp h).elim (fun a => ts a.1) (fun a => us a.1),h⟩⟩

/-- Every even relation is a signature cut when the binary relation space has at most
eight elements and contains an odd relation. -/
theorem encode {D C : Finset G} (hC : ShortestOddCircuit D C) (bound : (relations D).card ≤ 8) :
    ∃ sig : G → K, (∀ u, D.filter (fun x => test u (sig x) = 1) ∈ evens D) ∧
      ∀ R ∈ evens D, R = ∅ ∨ ∃ u, R = D.filter (fun x => test u (sig x) = 1) := by
  have half := twice_even hC
  obtain ⟨T,t,U,u,cover⟩ := two_masks D (by omega)
  obtain ⟨z,o,b⟩ := cut_sets (mem_rel.mp (mem_even.mp t).1).1 (mem_rel.mp (mem_even.mp u).1).1
  refine ⟨mask T U, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact (congrArg (fun V => V ∈ evens D) z).mpr u
    · exact (congrArg (fun V => V ∈ evens D) o).mpr t
    · exact (congrArg (fun V => V ∈ evens D) b).mpr (symm_even t u)
  · intro R hr
    rcases cover R hr with e | a | a | a
    · exact Or.inl e
    · exact Or.inr ⟨1,a.trans o.symm⟩
    · exact Or.inr ⟨0,a.trans z.symm⟩
    · exact Or.inr ⟨2,a.trans b.symm⟩

end Green51ShortRelationCode

namespace Green51ShortRelationCode
open Finset Green53ParityThreshold
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

/-- A zero-sum subfamily is a binary kernel vector. Rank-nullity bounds their number
from the actual size and the rank of the connection set. -/
theorem at_most_eight (D : Finset G) (bound : D.card ≤ Module.finrank F (Submodule.span F (D:Set G)) + 3) :
    (relations D).card ≤ 8 := by
  let A := Fintype.linearCombination F (fun x : D => (x:G))
  let f (S : ↥(relations D)) (x : D) : F := if (x:G) ∈ S.val then 1 else 0
  have zero (S : ↥(relations D)) : f S ∈ A.ker := by
    obtain ⟨sub, sum⟩ := mem_rel.mp S.property
    change (∑ x : D, (if (x:G) ∈ S.val then (1:F) else 0) • (x:G)) = 0
    rw [sum_coe_sort D (fun x : G => (if x ∈ S.val then (1:F) else 0) • x)]
    simp only [ite_smul,one_smul,zero_smul,←sum_filter]
    have eq : D.filter (fun x => x ∈ S.val) = S.val := by
      ext x
      simp only [mem_filter]
      exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    rwa [eq]
  let e (S : ↥(relations D)) : A.ker := ⟨f S,zero S⟩
  have inj : Function.Injective e := by
    intro S T h
    have same : f S = f T := congrArg Subtype.val h
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ D
    · have v := congrFun same ⟨x,hx⟩
      by_cases hs : x ∈ S.val <;> by_cases ht : x ∈ T.val <;> simp_all [f]
    · have s := (mem_rel.mp S.property).1
      have t := (mem_rel.mp T.property).1
      exact ⟨fun h => (hx (s h)).elim,fun h => (hx (t h)).elim⟩
  have ra : A.range = Submodule.span F (D : Set G) := by
    rw [show A.range = _ from Fintype.range_linearCombination F (fun x : D => (x:G))]
    congr 1
    exact Subtype.range_coe
  have dim := A.finrank_range_add_finrank_ker
  rw [ra] at dim
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at dim
  have m : Module.finrank F A.ker ≤ 3 := by omega
  let : Fintype A.ker := Fintype.ofFinite _
  have count := Fintype.card_le_of_injective e inj
  rw [Fintype.card_coe,Module.card_eq_pow_finrank (K:=F),ZMod.card] at count
  exact count.trans (Nat.pow_le_pow_right (by decide) m)

end Green51ShortRelationCode

#print axioms Green51ShortRelationCode.mask
#print axioms Green51ShortRelationCode.cut_sets
#print axioms Green51ShortRelationCode.encode
#print axioms Green51ShortRelationCode.at_most_eight
