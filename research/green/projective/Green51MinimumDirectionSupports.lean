import Green51OddRelationCharts
import Green51DirectionNullity

/-! # Shortest direction supports and complementary linear cuts -/

namespace Green51FourCuts
open Finset Green51AffineRows Green51DirectionColumns Green51GirthFrame Green53ParityThreshold
open scoped Classical
variable {G:Type*} [AddCommGroup G] [Module F G] [DecidableEq G]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem refit (v:ι → G) (P:Finset ι)
    (agree:∀ x,readOn (matrix v).ker P x=readOn (matrix v).ker univ x) :
    ∃ l:G →ₗ[F] F,∀ i,l (v i)=if i∈P then 0 else 1 := by
  classical
  have values (S:Finset ι) (x:(matrix v).ker) :
      (∑ i∈S,col v i) x=readOn (matrix v).ker S x := by
    simp [col,readOn,LinearMap.sum_apply]
  have eq : (∑ i∈P,col v i)=∑ i,col v i := LinearMap.ext (fun x => by
    rw [values,values];exact agree x)
  have sum := sum_sdiff (f:=col v) (subset_univ P)
  have zero : (∑ i∈univ \ P,col v i)=0 := by
    rw [←eq] at sum
    exact add_right_cancel (sum.trans (zero_add _).symm)
  obtain ⟨l,yes⟩ := cut v _ zero
  exact ⟨l,fun i => by by_cases e:i∈P <;> simp [yes,e]⟩

theorem smallest_row {D C:Finset G} (h:ShortestOddCircuit D C) :
    ∃ u:(matrix (fun a:D => (a:G))).ker,
      readOn _ univ u=1 ∧ (supportOn univ u.val).card=C.card ∧
        ∀ x: (matrix (fun a:D => (a:G))).ker,readOn _ univ x=1 →
          C.card≤(supportOn univ x.val).card := by
  classical
  let v (a:D) := (a:G)
  let e : D ↪ G := Function.Embedding.subtype _
  let S := univ.filter (fun a:D => (a:G)∈C)
  have recover : S.map e=C := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp ha).2
    · intro hx
      exact mem_map.mpr ⟨⟨x,h.1 hx⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have sr : (∑ i∈S,v i)=0 := by
    have origin := h.2.2.1
    rw [←recover,sum_map] at origin
    exact origin
  let u : (matrix v).ker := ⟨_,indicator_mem v S sr⟩
  have support : supportOn univ u.val=S := by ext i;simp [supportOn,u]
  have same : (supportOn univ u.val).card=C.card := by rw [support,←recover,card_map]
  refine ⟨u,by rw [eval_card,same];exact h.2.1.natCast_zmod_two,same,?_⟩
  intro x odd
  let R := supportOn univ x.val
  have zero := x.property
  change Fintype.linearCombination F v x.val=0 at zero
  rw [Green51DirectionRelations.combination_support] at zero
  have rel : (∑ a∈R.map e,a)=0 := by rw [sum_map];exact zero
  have subset : R.map e⊆D := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    exact i.property
  rw [eval_card] at odd
  have bound := h.2.2.2 _ subset (by simpa [R] using ZMod.natCast_eq_one_iff_odd.mp odd) rel
  simpa [R] using bound
end Green51FourCuts

#print axioms Green51FourCuts.refit
#print axioms Green51FourCuts.smallest_row
