import Erdos722HigherRankFailureFraction
import Erdos722ConditionedMarkTests

/-! First moments of the individual witnesses before taking the union of
failing permutations. This retains multiplicities when one label has many collisions. -/
namespace Erdos722.ResilientOrbits
open Finset Equiv CyclicPacking RegularPacking BlockRefinements HigherRegularPacking CriticalOrbitPacking
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X] {G : Type*} [Group G] [Fintype G]

theorem rank_witness_sum {r k j : ℕ} (D : Finset (Finset X)) (τ : Perm X) (free : ∀ x,τ x≠x)
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (two : 2≤k) (jr : j≤r) (rk : r≤k) (room : 2*k≤Fintype.card X) :
    (∑ e∈rankPairs D j,((labelHits e.1 e.2 τ).card:ℝ)) ≤ (Fintype.card X).factorial*pairEnvelope (Fintype.card X) r k j := by
  let v := Fintype.card X
  let F := v.factorial
  let B := (v.choose r:ℝ)/(k.choose r)
  let P := B*k.choose j*(v-j).choose (r-j)/(k-j).choose (r-j)
  let R := (F:ℝ)*overlapNumerator v k j/((v.choose k:ℝ)*k.choose j*(v-k).choose (k-j))
  have bk : 0<(k.choose r:ℝ) := by exact_mod_cast Nat.choose_pos rk
  have bj : 0<(k.choose j:ℝ) := by exact_mod_cast Nat.choose_pos (jr.trans rk)
  have lk : 0<((k-j).choose (r-j):ℝ) := by exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right rk _)
  have vk : 0<(v.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by dsimp [v];omega : k≤v)
  have vj : 0<((v-k).choose (k-j):ℝ) := by exact_mod_cast Nat.choose_pos (by dsimp [v];omega : k-j≤v-k)
  have bnd : (D.card:ℝ)≤B := (le_div_iff₀ bk).mpr (by exact_mod_cast partial_block_count D uniform thin)
  have pairs : ((rankPairs D j).card:ℝ)≤P := by
    apply (le_div_iff₀ lk).mpr
    have raw := rank_pair_count D uniform thin jr
    calc
      _≤D.card*((k.choose j:ℝ)*(v-j).choose (r-j)) := by exact_mod_cast raw
      _≤B*((k.choose j:ℝ)*(v-j).choose (r-j)) := mul_le_mul_of_nonneg_right bnd (by positivity)
      _=_ := (mul_assoc ..).symm
  have rate (e) (he : e∈rankPairs D j) : ((labelHits e.1 e.2 τ).card:ℝ)≤R := by
    obtain ⟨both,rank⟩ := mem_filter.mp he
    obtain ⟨a,b⟩ := mem_product.mp both
    apply (le_div_iff₀ (mul_pos (mul_pos vk bj) vj)).mpr
    have raw := weighted_match_bound τ free two (uniform _ a) (uniform _ b) rank
    dsimp only [F]
    rw [mul_comm]
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_assoc] using (Nat.cast_le (α:=ℝ)).mpr raw
  have non : 0≤R := by dsimp [R];positivity
  calc
    _≤((rankPairs D j).card:ℝ)*R := by simpa using sum_le_sum rate
    _≤P*R := mul_le_mul_of_nonneg_right pairs non
    _=_ := by
      change P*R=(F:ℝ)*pairEnvelope v r k j
      dsimp only [P,B,R,pairEnvelope]
      field_simp

theorem fixed_witness_sum {r k : ℕ} (D : Finset (Finset G)) (g : G) (ne : g≠1)
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (rk : r≤k) (room : 2*k≤Fintype.card G) :
    (∑ A∈D,((blockHit (fixedBlocks g k) A).card:ℝ)) ≤
      (Fintype.card G).factorial*selfEnvelope (Fintype.card G) r k := by
  let v := Fintype.card G
  have kr : 0<(k.choose r:ℝ) := by exact_mod_cast Nat.choose_pos rk
  have vk : 0<(v.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by dsimp [v];omega : k≤v)
  have b : (D.card:ℝ)≤v.choose r/(k.choose r:ℝ) :=
    (le_div_iff₀ kr).mpr (by exact_mod_cast partial_block_count D uniform thin)
  let R := (selfNumerator v k:ℝ)/(v.choose k:ℝ)*v.factorial
  have rate (A : Finset G) (h : A∈D) : ((blockHit (fixedBlocks g k) A).card:ℝ)≤R := by
    rw [self_label_rate g (uniform A h)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast self_block_envelope g ne room)
      vk.le) (Nat.cast_nonneg _)
  calc
    _≤(D.card:ℝ)*R := by simpa using sum_le_sum rate
    _≤v.choose r/(k.choose r:ℝ)*R := mul_le_mul_of_nonneg_right b (by dsimp [R];positivity)
    _=_ := by dsimp only [R,selfEnvelope,v];ring

abbrev collisionIndex (D : Finset (Finset G)) (r : ℕ) :=
  ((j : Fin r) × ↥(rankPairs D j.val)) ⊕ ↥D
abbrev directions (G : Type*) [Group G] [Fintype G] := ↥((univ : Finset G).erase 1)

def collisionSource (D : Finset (Finset G)) (r : ℕ) : collisionIndex D r → Mark G
  | .inl p => p.2.val
  | .inr A => (A.val,A.val)

def regularMatch (g : G) (q : Mark G) : Prop := q.1.map (Equiv.mulRight g).toEmbedding=q.2

theorem witness_test_off (z : G) (A B : Finset G) :
    testLabels (A,B) (regularMatch z)=labelHits A B (Equiv.mulRight z) := rfl

theorem witness_test_diag (z : G) {A : Finset G} {k : ℕ} (sz : A.card=k) :
    testLabels (A,A) (regularMatch z)=blockHit (fixedBlocks z k) A := by
  ext g
  change g∈univ.filter (fun σ : Perm G => regularMatch z (mapped σ (A,A))) ↔ _
  rw [mem_filter]
  simp [regularMatch,mapped,blockHit,fixedBlocks,sz]

omit [Group G] [Fintype G] in
theorem collision_shape {D : Finset (Finset G)} {r k : ℕ} (u : ∀ A∈D,A.card=k)
    (j : collisionIndex D r) : (collisionSource D r j).1.card=k ∧ (collisionSource D r j).2.card=k := by
  rcases j with ⟨i,e,he⟩|⟨A,hA⟩
  · obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp he).1
    exact ⟨u _ ha,u _ hb⟩
  · exact ⟨u _ hA,u _ hA⟩

theorem witness_total {r k : ℕ} (D : Finset (Finset G)) (u : ∀ A∈D,A.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (two : 2≤k) (rk : r≤k) (room : 2*k≤Fintype.card G) :
    (∑ z : directions G × collisionIndex D r,((testLabels (collisionSource D r z.2) (regularMatch z.1.val)).card : ℝ))
      ≤(Fintype.card G).factorial*failureEnvelope (Fintype.card G) r k := by
  let v := Fintype.card G
  let C := (∑ j∈range r,pairEnvelope v r k j)+selfEnvelope v r k
  have one (z : directions G) :
      (∑ j : collisionIndex D r,((testLabels (collisionSource D r j) (regularMatch z.val)).card : ℝ))
        ≤v.factorial*C := by
    have nz := (mem_erase.mp z.property).1
    have free (x : G) : (Equiv.mulRight z.val) x≠x := fun h => nz (mul_eq_left.mp h)
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    have off (j : Fin r) :
        (∑ e : rankPairs D j.val,((testLabels (collisionSource D r (.inl ⟨j,e⟩)) (regularMatch z.val)).card : ℝ))
          ≤v.factorial*pairEnvelope v r k j.val := by
      have h := rank_witness_sum D _ free u thin two j.isLt.le rk room
      rw [←Finset.sum_coe_sort] at h
      exact h
    have diag : (∑ A : D,((testLabels (collisionSource D r (.inr A)) (regularMatch z.val)).card : ℝ))
        ≤v.factorial*selfEnvelope v r k := by
      have h := fixed_witness_sum D z.val nz u thin rk room
      rw [←Finset.sum_coe_sort] at h
      simpa only [collisionSource,fun A : D => witness_test_diag z.val (u A.val A.property)] using h
    have h := add_le_add (sum_le_sum (s:=univ) (fun j _ => off j)) diag
    rw [←mul_sum,Fin.sum_univ_eq_sum_range,←mul_add] at h
    exact h
  rw [Fintype.sum_prod_type]
  have h := sum_le_sum (s:=(univ : Finset (directions G))) (fun z _ => one z)
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  have hc : 0≤C := by dsimp [C,pairEnvelope,selfEnvelope];positivity
  have count : Fintype.card (directions G)≤v := by rw [Fintype.card_coe];exact card_le_univ _
  apply h.trans
  calc
    _≤(v:ℝ)*(v.factorial*C) := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (mul_nonneg (Nat.cast_nonneg _) hc)
    _=_ := by simp only [C,failureEnvelope,←mul_sum];ring

theorem no_regular_match {r : ℕ} (D : Finset (Finset G))
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) (σ : Perm G)
    (avoid : ∀ z : directions G × collisionIndex D r,¬regularMatch z.1.val (mapped σ (collisionSource D r z.2))) :
    ∀ g : G,g≠1 → ∀ A∈D,∀ B∈D,¬translateMatch A B (Equiv.mulRight g) σ := by
  intro g hg A ha B hb
  let z : directions G := ⟨g,mem_erase.mpr ⟨hg,mem_univ _⟩⟩
  by_cases eq : A=B
  · subst B
    exact avoid (z,.inr ⟨A,ha⟩)
  · let t : Fin r := ⟨(B∩A).card,thin B hb A ha (Ne.symm eq)⟩
    exact avoid (z,.inl ⟨t,⟨(A,B),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩⟩)

#print axioms witness_total
#print axioms no_regular_match
#print axioms rank_witness_sum
#print axioms fixed_witness_sum
end
end Erdos722.ResilientOrbits
