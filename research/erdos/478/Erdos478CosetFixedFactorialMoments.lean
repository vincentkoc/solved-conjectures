import Erdos478PairCosetMoments
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Data.Nat.Choose.Basic

/-! A finite coset containing every even permutation has the exact
fixed-point binomial moments through degree n−2. -/
namespace Erdos478.PoissonGaps
open Equiv Function Finset MulAction FrobeniusCounts
open scoped Classical
noncomputable section
variable {G Y : Type*} [Group G] [Fintype Y] [DecidableEq Y] [MulAction G Y]

def fixedEmbeddings (m : ℕ) (g : G) :
    fixedBy (Fin m ↪ Y) g ≃ (Fin m ↪ fixedBy Y g) where
  toFun e := ⟨fun i => ⟨e.val i,congrArg (fun f : Fin m ↪ Y => f i) (mem_fixedBy.mp e.prop)⟩,
    fun _ _ h => e.val.injective (congrArg Subtype.val h)⟩
  invFun f := ⟨f.trans (Function.Embedding.subtype _),mem_fixedBy.mpr (Embedding.ext (fun i => (f i).prop))⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq Y] in
theorem fixed_embedding_count (m : ℕ) (g : G) :
    fixedCount (Fin m ↪ Y) g=(fixedCount Y g).descFactorial m := by
  rw [fixedCount,Nat.card_congr (fixedEmbeddings (Y:=Y) m g)]
  let : Fintype (fixedBy Y g) := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,fixedCount]

theorem alternating_coset_choose (N : Subgroup G) [Fintype N] (m : ℕ) (fit : m+2≤Fintype.card Y)
    (alt : alternatingGroup Y≤N.map (MulAction.toPermHom G Y)) (g : G) :
    uniform N (fun n => (((fixedCount Y (n.val*g)).choose m:ℕ):ℝ))=1/m.factorial := by
  have large : m≤Nat.card Y-2 := by rw [Nat.card_eq_fintype_card];omega
  let : Nonempty (Fin m ↪ Y) := Function.Embedding.nonempty_of_card_le (by simpa using (show m≤Fintype.card Y by omega))
  let : IsMultiplyPretransitive (alternatingGroup Y) Y (Nat.card Y-2) := alternatingGroup.isMultiplyPretransitive Y
  let : IsMultiplyPretransitive (alternatingGroup Y) Y m := isMultiplyPretransitive_of_le large (Nat.sub_le _ _)
  have transit (x y : Fin m ↪ Y) : ∃ n : N,n.val • x=y := by
    obtain ⟨a,ha⟩ := exists_smul_eq (alternatingGroup Y) x y
    obtain ⟨b,hb,eq⟩ := alt a.prop
    refine ⟨⟨b,hb⟩,Embedding.ext (fun i => ?_)⟩
    have use := congrArg (fun z : Perm Y => z (x i)) eq
    exact use.trans (congrArg (fun z : Fin m ↪ Y => z i) ha)
  have mean := transitive_coset_mean N transit g
  simp only [fixed_embedding_count,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at mean
  let h (n : N) : ℝ := (fixedCount Y (n.val*g)).choose m
  change uniform N ((m.factorial:ℝ) • h)=1 at mean
  rw [map_smul,smul_eq_mul] at mean
  exact (eq_div_iff (by positivity : (m.factorial:ℝ)≠0)).mpr (by change uniform N h * _ = _;rwa [mul_comm])
#print axioms fixed_embedding_count
#print axioms alternating_coset_choose
end
end Erdos478.PoissonGaps
