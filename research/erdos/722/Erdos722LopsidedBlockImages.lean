import Erdos722CommonBlockSizeBias
import Erdos722LopsidedAvoidance

/-! Simultaneous avoidance of prescribed subset images under a uniform permutation. -/
namespace Erdos722.SubsystemPacking
open Finset Equiv PoissonOverlap
noncomputable section
variable {X I : Type*} [DecidableEq X] [Fintype X] [DecidableEq I] [Fintype I]

structure ImageEvent (X : Type*) where
  source : Finset X
  target : Finset X
  same : source.card = target.card

def ImageEvent.Hits (e : ImageEvent X) (g : Perm X) : Prop :=
  e.source.map g.toEmbedding = e.target

def ImageEvent.charge (e : ImageEvent X) : ℝ :=
  (((Fintype.card X).choose e.source.card : ℝ))⁻¹

def nearEvents (E : I → ImageEvent X) (i : I) : Finset I :=
  univ.filter fun j => ¬Disjoint (E i).source (E j).source ∨ ¬Disjoint (E i).target (E j).target

omit [Fintype X] in
private theorem keeps_remote {e d : ImageEvent X} {g : Perm X} (hit : d.Hits g)
    (hs : Disjoint e.source d.source) (ht : Disjoint e.target d.target) :
    d.Hits (forceBlock e.source e.target g) := by
  let C := e.source.map g.toEmbedding
  have same : C.card=e.target.card := by simpa [C] using e.same
  have away : Disjoint C d.target := by
    rw [←show d.source.map g.toEmbedding=d.target from hit]
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    obtain ⟨z,hz,eq⟩ := mem_map.mp hz
    exact disjoint_left.mp hs hx (g.injective eq ▸ hz)
  have fixed (y) (hy : y∈d.target) : mover C e.target y=y :=
    (mover_spec same).1 y (by
      intro h
      exact (mem_union.mp h).elim (fun a => disjoint_left.mp away a hy)
        (fun a => disjoint_left.mp ht a hy))
  change d.source.map (mover C e.target*g).toEmbedding=d.target
  calc
    _ = (d.source.map g.toEmbedding).map (mover C e.target).toEmbedding := by rw [map_map]; rfl
    _ = d.target := by
      rw [show d.source.map g.toEmbedding=d.target from hit,map_eq_image]
      exact image_congr (g:=id) (fun y hy => fixed y hy) |>.trans image_id

private def indicator (E : I → ImageEvent X) (S : Finset I) (g : Perm X) : ℝ :=
  by
  classical
  exact if ∀ i∈S, ¬(E i).Hits g then 1 else 0

omit [DecidableEq X] [Fintype X] in
private theorem indicator_mono (E : I → ImageEvent X) {S T : Finset I} (h : S⊆T) (g : Perm X) :
    indicator E T g ≤ indicator E S g := by
  classical
  unfold indicator
  split_ifs with hT hS hS
  all_goals try norm_num
  exact hS (fun i hi => hT i (h hi))

private theorem remote_cost (E : I → ImageEvent X) (S : Finset I) (i : I) :
    (∑ g,indicator E S g) - (∑ g,indicator E (insert i S) g) ≤
      (E i).charge * ∑ g,indicator E (S\nearEvents E i) g := by
  classical
  let e := E i
  let T := S\nearEvents E i
  let denom : ℝ := (Fintype.card X).choose e.source.card
  have pos : 0<denom := by
    dsimp [denom]
    exact_mod_cast Nat.choose_pos (Finset.card_le_univ e.source)
  have diff : (∑ g,indicator E S g)-(∑ g,indicator E (insert i S) g) =
      ∑ g∈imageFibre e.source e.target,indicator E S g := by
    rw [←sum_sub_distrib]
    simp only [imageFibre,sum_filter]
    apply sum_congr rfl
    intro g _
    by_cases hits : (E i).Hits g
    · simp [indicator,show e.source.map g.toEmbedding=e.target from hits,hits]
    · simp [indicator,show e.source.map g.toEmbedding≠e.target from hits,hits]
  have forced (g : Perm X) : indicator E S (forceBlock e.source e.target g) ≤ indicator E T g := by
    unfold indicator
    split_ifs with ok normal normal
    all_goals try norm_num
    exfalso
    apply normal
    intro j hj hit
    obtain ⟨inS,far⟩ := mem_sdiff.mp hj
    have disj : Disjoint e.source (E j).source ∧ Disjoint e.target (E j).target := by
      simpa [nearEvents,e] using far
    exact ok j inS (keeps_remote hit disj.1 disj.2)
  have bound := sum_le_sum (s:=(univ : Finset (Perm X))) (fun g _ => forced g)
  rw [force_total rfl e.same.symm] at bound
  rw [diff]
  change _ ≤ denom⁻¹ * _
  rwa [←div_eq_inv_mul,le_div_iff₀ pos,mul_comm]

/-- A quantitative permutation packing criterion for subset images of possibly
different cardinalities. Remote events have disjoint sources and disjoint targets. -/
theorem exists_avoiding_images (E : I → ImageEvent X)
    (small : ∀ i,2*(E i).charge<1)
    (weight : ∀ i,(∑ j∈nearEvents E i,2*(E j).charge)≤1/2) :
    ∃ g : Perm X, ∀ i,¬(E i).Hits g := by
  classical
  let f (S : Finset I) : ℝ := ∑ g,indicator E S g
  have zero : 0<f ∅ := by simp [f,indicator]; positivity
  have nn (S : Finset I) : 0≤f S := sum_nonneg fun g _ => by unfold indicator;split <;> norm_num
  have nonneg (i : I) : 0≤(E i).charge := by unfold ImageEvent.charge; positivity
  have good := lopsided_avoidance f (nearEvents E) (fun i => (E i).charge) zero nn
    (fun _ _ h => sum_le_sum (fun g _ => indicator_mono E h g)) nonneg small weight
    (fun S i _ => remote_cost E S i) univ
  by_contra! missing
  have allZero (g : Perm X) : indicator E univ g=0 := by
    obtain ⟨i,hit⟩ := missing g
    exact if_neg (fun h => h i (mem_univ _) hit)
  simp [f,allZero] at good

#print axioms exists_avoiding_images
end
end Erdos722.SubsystemPacking
