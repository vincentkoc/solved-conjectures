import Erdos722MarkedPairSizeBias
import Erdos722LopsidedAvoidance

/-! Forcing a pair of prescribed block images preserves every remote hit.
The reciprocal orbit size gives the charge of the marked event. -/
namespace Erdos722.CriticalOrbitPacking
open Finset Equiv PoissonOverlap OddRegularPoisson SubsystemPacking
open scoped Classical
noncomputable section
variable {X I : Type*} [DecidableEq X] [Fintype X] [Fintype I] [DecidableEq I]

abbrev Mark (X : Type*) := Finset X × Finset X

def support (P : Mark X) := P.1 ∪ P.2

def profile (P : Mark X) := (P.1.card,P.2.card,(P.2 ∩ P.1).card)

def mapped (g : Perm X) (P : Mark X) : Mark X := (P.1.map g.toEmbedding,P.2.map g.toEmbedding)

def orbitSize (v a b i : ℕ) := v.choose a * (a.choose i * (v-a).choose (b-i))

def cost (P : Mark X) : ℝ :=
  ((orbitSize (Fintype.card X) P.1.card P.2.card (P.2∩P.1).card : ℝ))⁻¹

def near (P Q : I → Mark X) (i : I) : Finset I :=
  univ.filter (fun j => ¬ Disjoint (support (P i)) (support (P j)) ∨
    ¬ Disjoint (support (Q i)) (support (Q j)))

theorem orbitSize_pos (P : Mark X) :
    0 < orbitSize (Fintype.card X) P.1.card P.2.card (P.2∩P.1).card := by
  have cap := card_le_univ (P.2∪P.1)
  have eq := card_union_add_card_inter P.2 P.1
  have i := card_le_card (inter_subset_right (s₁:=P.2) (s₂:=P.1))
  apply Nat.mul_pos (Nat.choose_pos (card_le_univ _))
  exact Nat.mul_pos (Nat.choose_pos i) (Nat.choose_pos (by omega))

omit [Fintype X] in
private theorem remote_hit {P Q R T : Mark X} {g : Perm X}
    (same : profile P = profile Q) (hit : mapped g R = T)
    (src : Disjoint (support P) (support R)) (dst : Disjoint (support Q) (support T)) :
    mapped (forceMarked P.1 P.2 Q.1 Q.2 g) R = T := by
  have shape : P.1.card=Q.1.card ∧ P.2.card=Q.2.card ∧
      (P.2∩P.1).card=(Q.2∩Q.1).card := by simpa [profile] using same
  have hs : (P.1.map g.toEmbedding).card=Q.1.card ∧ (P.2.map g.toEmbedding).card=Q.2.card ∧
      (P.2.map g.toEmbedding∩P.1.map g.toEmbedding).card=(Q.2∩Q.1).card := by
    simpa only [card_map,←map_inter] using shape
  let u := markedMover (P.1.map g.toEmbedding) (P.2.map g.toEmbedding) Q.1 Q.2
  have target : (support R).map g.toEmbedding=support T := by
    rw [←hit];simp [support,mapped,map_union]
  have dis : Disjoint ((support P).map g.toEmbedding) (support T) := by
    rw [←target]
    exact (Finset.disjoint_map _).mpr src
  have fixed (y : X) (hy : y∈support T) : u y=y := by
    apply (markedMover_spec hs).1
    intro h
    rcases mem_union.mp h with hp|hq
    · exact disjoint_left.mp dis (by simpa only [support,map_union] using hp) hy
    · exact disjoint_left.mp dst hq hy
  have part (A B : Finset X) (h : A.map g.toEmbedding=B) (sub : B⊆support T) :
      A.map (u*g).toEmbedding=B := by
    rw [show A.map (u*g).toEmbedding=(A.map g.toEmbedding).map u.toEmbedding by rw [map_map];rfl,h,map_eq_image]
    exact (image_congr (g:=id) (fun x hx => fixed x (sub hx))).trans image_id
  exact Prod.ext (part R.1 T.1 (congrArg Prod.fst hit) subset_union_left)
    (part R.2 T.2 (congrArg Prod.snd hit) subset_union_right)

private def survives (P Q : I → Mark X) (S : Finset I) (g : Perm X) : ℝ :=
  if ∀ i∈S,mapped g (P i)≠Q i then 1 else 0

omit [Fintype X] in
private theorem survives_mono (P Q : I → Mark X) {S T : Finset I} (h : S⊆T) (g : Perm X) :
    survives P Q T g ≤ survives P Q S g := by
  unfold survives
  split_ifs with hT hS hS
  all_goals try norm_num
  exact hS (fun i hi => hT i (h hi))

private theorem remote_cost (P Q : I → Mark X) (same : ∀ i,profile (P i)=profile (Q i))
    (S : Finset I) (i : I) :
    (∑ g,survives P Q S g)-(∑ g,survives P Q (insert i S) g) ≤
      cost (P i)*∑ g,survives P Q (S\near P Q i) g := by
  let a := P i
  let b := Q i
  have shape : a.1.card=b.1.card ∧ a.2.card=b.2.card ∧ (a.2∩a.1).card=(b.2∩b.1).card := by
    simpa [profile,a,b] using same i
  have diff : (∑ g,survives P Q S g)-(∑ g,survives P Q (insert i S) g)=
      ∑ g∈pairFibre a.1 b.1 a.2 b.2,survives P Q S g := by
    rw [←sum_sub_distrib]
    simp only [pairFibre,imageFibre,sum_filter]
    apply sum_congr rfl
    intro g _
    by_cases h₁ : a.1.map g.toEmbedding=b.1 <;> by_cases h₂ : a.2.map g.toEmbedding=b.2
    all_goals simp [survives,mapped,Prod.ext_iff,a,b] at h₁ h₂ ⊢
    all_goals simp [h₁,h₂]
  have forced (g : Perm X) : survives P Q S (forceMarked a.1 a.2 b.1 b.2 g) ≤
      survives P Q (S\near P Q i) g := by
    unfold survives
    split_ifs with ok normal normal
    all_goals try norm_num
    exfalso
    apply normal
    intro j hj hit
    obtain ⟨ins,far⟩ := mem_sdiff.mp hj
    have ds : Disjoint (support (P i)) (support (P j)) ∧ Disjoint (support (Q i)) (support (Q j)) :=
      by simpa [near] using far
    exact ok j ins (remote_hit (same i) hit ds.1 ds.2)
  have bound := sum_le_sum (s:=(univ : Finset (Perm X))) (fun g _ => forced g)
  rw [marked_force_total rfl rfl shape.1.symm shape.2.1.symm rfl shape.2.2.symm] at bound
  rw [diff, cost, ←div_eq_inv_mul, le_div_iff₀ (by exact_mod_cast orbitSize_pos a),mul_comm]
  exact bound

/-- A local lemma for marked block images with arbitrary overlap profiles. -/
theorem exists_avoiding_marks (P Q : I → Mark X) (same : ∀ i,profile (P i)=profile (Q i))
    (small : ∀ i,2*cost (P i)<1) (budget : ∀ i,(∑ j∈near P Q i,2*cost (P j))≤1/2) :
    ∃ g : Perm X,∀ i,mapped g (P i)≠Q i := by
  let f (S : Finset I) : ℝ := ∑ g,survives P Q S g
  have pos : 0<f ∅ := by simp [f,survives];positivity
  have nn (S : Finset I) : 0≤f S := sum_nonneg fun g _ => by unfold survives;split <;> norm_num
  have good := lopsided_avoidance f (near P Q) (fun i => cost (P i)) pos nn
    (fun _ _ h => sum_le_sum (fun g _ => survives_mono P Q h g)) (fun _ => by unfold cost;positivity)
    small budget (fun S i _ => remote_cost P Q same S i) univ
  by_contra! missing
  have zero (g : Perm X) : survives P Q univ g=0 := by
    obtain ⟨i,hit⟩ := missing g
    exact if_neg (fun h => h i (mem_univ _) hit)
  simp [f,zero] at good

#print axioms orbitSize_pos
#print axioms exists_avoiding_marks
end
end Erdos722.CriticalOrbitPacking
