import Erdos722ConditionedAvoidanceCounts
import Erdos722MarkedDirectionEvents

/-! Conditioning a permutation on avoiding block images retains a first-moment
bound for an additional family of marked collisions. -/
namespace Erdos722.ResilientOrbits
open Finset Equiv CriticalOrbitPacking PoissonOverlap OddRegularPoisson SubsystemPacking
open scoped Classical
noncomputable section
variable {X I J : Type*} [DecidableEq X] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]

omit [Fintype X] in
private theorem forcing_preserves_hit {P Q R T : Mark X} {g : Perm X}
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

def allowed (P Q : I → Mark X) (S : Finset I) (g : Perm X) : ℝ :=
  if ∀ i∈S,mapped g (P i)≠Q i then 1 else 0

def mass (P Q : I → Mark X) (S : Finset I) : ℝ := ∑ g, allowed P Q S g

def hitMass (P Q : I → Mark X) (S : Finset I) (a b : Mark X) : ℝ :=
  ∑ g∈pairFibre a.1 b.1 a.2 b.2,allowed P Q S g

def neighbours (P Q : I → Mark X) (a b : Mark X) : Finset I :=
  univ.filter fun i => ¬Disjoint (support a) (support (P i)) ∨ ¬Disjoint (support b) (support (Q i))

theorem remote_mass (P Q : I → Mark X) (S : Finset I) {a b : Mark X} (same : profile a=profile b) :
    hitMass P Q S a b ≤ cost a * mass P Q (S\neighbours P Q a b) := by
  have shape : a.1.card=b.1.card ∧ a.2.card=b.2.card ∧ (a.2∩a.1).card=(b.2∩b.1).card := by
    simpa [profile] using same
  have forced (g : Perm X) : allowed P Q S (forceMarked a.1 a.2 b.1 b.2 g) ≤
      allowed P Q (S\neighbours P Q a b) g := by
    unfold allowed
    split_ifs with ok normal normal
    all_goals try norm_num
    exfalso
    apply normal
    intro j hj hit
    obtain ⟨ins,far⟩ := mem_sdiff.mp hj
    have ds : Disjoint (support a) (support (P j)) ∧ Disjoint (support b) (support (Q j)) :=
      by simpa [neighbours] using far
    exact ok j ins (forcing_preserves_hit same hit ds.1 ds.2)
  have bound := sum_le_sum (s:=(univ : Finset (Perm X))) (fun g _ => forced g)
  rw [marked_force_total rfl rfl shape.1.symm shape.2.1.symm rfl shape.2.2.symm] at bound
  rw [cost, ←div_eq_inv_mul, le_div_iff₀ (by exact_mod_cast orbitSize_pos a),mul_comm]
  exact bound

theorem mass_insert (P Q : I → Mark X) (S : Finset I) (i : I) :
    mass P Q S-mass P Q (insert i S)=hitMass P Q S (P i) (Q i) := by
  rw [mass,mass,←sum_sub_distrib]
  simp only [hitMass,pairFibre,imageFibre,sum_filter]
  apply sum_congr rfl
  intro g _
  by_cases h₁ : (P i).1.map g.toEmbedding=(Q i).1 <;> by_cases h₂ : (P i).2.map g.toEmbedding=(Q i).2
  all_goals simp [allowed,mapped,Prod.ext_iff] at h₁ h₂ ⊢
  all_goals simp [h₁,h₂]

theorem mass_nonnegative (P Q : I → Mark X) (S : Finset I) : 0≤mass P Q S := by
  apply sum_nonneg
  intro g _
  unfold allowed
  split <;> norm_num

theorem mass_antitone (P Q : I → Mark X) : Antitone (mass P Q) := by
  intro S T sub
  apply sum_le_sum
  intro g _
  unfold allowed
  split_ifs with hT hS hS
  all_goals try norm_num
  exact hS (fun i hi => hT i (sub hi))

theorem relative_hit (P Q : I → Mark X) (same : ∀ i,profile (P i)=profile (Q i))
    (load : ∀ i,(∑ j∈near P Q i,2*cost (P j))≤1/2) (S : Finset I) {a b : Mark X}
    (shape : profile a=profile b) {η : ℝ} (small : η<1)
    (adj : (∑ i∈neighbours P Q a b,2*cost (P i))≤η) :
    (1-η)*hitMass P Q S a b≤cost a*mass P Q S := by
  apply transfer_remote_count (mass_nonnegative P Q) (mass_antitone P Q)
    (fun i => by dsimp [cost];positivity) load _ S (neighbours P Q a b) η (cost a) _ small
    (by dsimp [cost];positivity) adj (remote_mass P Q S shape)
  intro T i _
  rw [mass_insert]
  exact remote_mass P Q T (same i)

theorem hitMass_sum (P Q : I → Mark X) (S : Finset I) (a b : Mark X) :
    hitMass P Q S a b=∑ g : Perm X,if mapped g a=b then allowed P Q S g else 0 := by
  rw [hitMass]
  simp only [pairFibre,imageFibre,sum_filter]
  apply sum_congr rfl
  intro g _
  by_cases h₁ : a.1.map g.toEmbedding=b.1 <;> by_cases h₂ : a.2.map g.toEmbedding=b.2
  all_goals simp [mapped,Prod.ext_iff,h₁,h₂]

/-- An aggregate marked family with global charge below the retained fraction
can be excluded together with all conditioned image events. -/
theorem avoid_protected_marks (P Q : I → Mark X) (A B : J → Mark X)
    (same : ∀ i,profile (P i)=profile (Q i)) (shape : ∀ j,profile (A j)=profile (B j))
    (small : ∀ i,2*cost (P i)<1) (load : ∀ i,(∑ l∈near P Q i,2*cost (P l))≤1/2)
    {η : ℝ} (lt : η<1) (adj : ∀ j,(∑ i∈neighbours P Q (A j) (B j),2*cost (P i))≤η)
    (budget : ∑ j,cost (A j)<1-η) :
    ∃ g : Perm X,(∀ i,mapped g (P i)≠Q i) ∧ ∀ j,mapped g (A j)≠B j := by
  obtain ⟨σ,hσ⟩ := exists_avoiding_marks P Q same small load
  have positive : 0<mass P Q univ := by
    apply sum_pos'
    · intro g _
      dsimp [allowed]
      split <;> norm_num
    · exact ⟨σ,mem_univ _,by simp [allowed,hσ]⟩
  by_contra! fail
  have cover (g : Perm X) : allowed P Q univ g ≤ ∑ j : J,if mapped g (A j)=B j then allowed P Q univ g else 0 := by
    have nn : 0≤allowed P Q univ g := by unfold allowed;split <;> norm_num
    by_cases ok : ∀ i,mapped g (P i)≠Q i
    · obtain ⟨j,hj⟩ := fail g ok
      have h := single_le_sum (s:=univ) (f:=fun j : J => if mapped g (A j)=B j then allowed P Q univ g else 0)
        (fun j _ => by split <;> simp [nn]) (mem_univ j)
      simpa only [if_pos hj] using h
    · simp [allowed,ok]
  have hsum : mass P Q univ ≤ ∑ j,hitMass P Q univ (A j) (B j) := by
    simp_rw [hitMass_sum]
    rw [sum_comm]
    exact sum_le_sum (fun g _ => cover g)
  have scale := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr lt.le)
  have cap := sum_le_sum (s:=(univ : Finset J))
    (fun j _ => relative_hit P Q same load univ (shape j) lt (adj j))
  rw [←mul_sum,←sum_mul] at cap
  exact ((mul_lt_mul_of_pos_right budget positive).not_ge (scale.trans cap))

#print axioms hitMass_sum
#print axioms avoid_protected_marks
#print axioms remote_mass
#print axioms mass_insert
#print axioms mass_nonnegative
#print axioms mass_antitone
#print axioms relative_hit
end
end Erdos722.ResilientOrbits
