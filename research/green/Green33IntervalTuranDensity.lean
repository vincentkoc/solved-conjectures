import Green33IntervalCliqueNumber

/-! Turán's inequality on the actual input labels bounds all sums from efficient
interval rectangles, even when the partition and the interval lengths vary. -/
open Finset
open scoped Classical
namespace Green33GeometricCells
open Green33IntervalBlocks
variable {N : ℕ} [NeZero N] {ι : Type*} [DecidableEq ι]

omit [NeZero N] in
private theorem rect_comm (Y Z : Finset (ZMod N)) : rect Y Z = rect Z Y := by
  ext v
  constructor <;> intro h <;> obtain ⟨⟨y,z⟩,mem,rfl⟩ := mem_image.mp h <;>
    exact mem_image.mpr ⟨(z,y),mem_product.mpr (mem_product.mp mem).symm,add_comm ..⟩

def intervalGraph (A : Finset (ZMod N)) (f : ZMod N → ι) : SimpleGraph A where
  Adj x y := anyInterval A f (f x) (f y)
  symm := ⟨by
    rintro x y ⟨L,long,room,a,cap,hits⟩
    refine ⟨L,long,room,a,?_,?_⟩
    · simpa only [mul_comm (arm A f (f y)).card] using cap
    · rwa [rect_comm]⟩
  loopless := ⟨by rintro x ⟨L,edge⟩; exact distinct_arms _ edge⟩

private theorem output_edges (A : Finset (ZMod N)) (f : ZMod N → ι) :
    (outputs A f (anyInterval A f)).card ≤ (intervalGraph A f).edgeFinset.card := by
  classical
  let G := intervalGraph A f
  let addPair : Sym2 A → ZMod N := Sym2.lift ⟨fun x y : A => x.val+y.val,fun _ _ => add_comm ..⟩
  apply card_le_card_of_surjOn addPair
  rintro v h
  obtain ⟨i,j,hij,inside⟩ := (mem_outputs ..).mp h
  obtain ⟨⟨x,y⟩,mem,eq⟩ := mem_image.mp inside
  obtain ⟨hx,hy⟩ := mem_product.mp mem
  obtain ⟨xa,xi⟩ := mem_filter.mp hx
  obtain ⟨ya,yj⟩ := mem_filter.mp hy
  let X : A := ⟨x,xa⟩
  let Y : A := ⟨y,ya⟩
  refine ⟨Sym2.mk X Y,?_,eq⟩
  refine SimpleGraph.mem_edgeFinset.mpr ?_
  change anyInterval A f (f x) (f y)
  rwa [xi,yj]

/-- Uniform positive loss in the ordered input budget for every partition. -/
theorem uniform_interval_gap (A : Finset (ZMod N)) (f : ZMod N → ι) :
    12514*(outputs A f (anyInterval A f)).card ≤ 6256*A.card^2 := by
  classical
  by_cases crit : A.card^2≤3*N
  · let G := intervalGraph A f
    have free : G.CliqueFree (6257+1) := by
      intro T clique
      have small := interval_clique_bound A f crit T (fun x hx y hy ne => clique.isClique hx hy ne)
      have eq := clique.card_eq
      omega
    have upper := free.card_edgeFinset_le
    change G.edgeFinset.card ≤ _ at upper
    rw [←SimpleGraph.card_edgeFinset_turanGraph] at upper
    have bound := SimpleGraph.mul_card_edgeFinset_turanGraph_le (n:=Fintype.card A) (r:=6257)
    rw [Fintype.card_coe] at upper bound
    have edges := output_edges A f
    change _ ≤ G.edgeFinset.card at edges
    omega
  · have bound : (outputs A f (anyInterval A f)).card ≤ N := by
      simpa only [ZMod.card] using card_le_univ (outputs A f (anyInterval A f))
    omega

/-- Pair-budget excess B and rectangle holes h must have quadratic combined cost. -/
theorem uniform_interval_error (A : Finset (ZMod N)) (f : ZMod N → ι) (B h : ℕ)
    (size : A.card^2≤2*N+B) (holes : N≤(outputs A f (anyInterval A f)).card+h) :
    A.card^2 ≤ 6257*(B+2*h) ∧ 2*N ≤ 6256*B+12514*h := by
  have gap := uniform_interval_gap A f
  omega

#print axioms uniform_interval_gap
#print axioms uniform_interval_error
end Green33GeometricCells
