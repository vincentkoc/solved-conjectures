import Erdos722ResilientOrbitLabellings
import Erdos722HigherRankPrescribedGroups

/-! Disjoint full orbits of a list of prescribed partial systems under one right
regular action. Each new orbit contributes at most v times its number of blocks. -/
namespace Erdos722.ResilientOrbits
open Finset Equiv CyclicPacking RegularPacking BlockRefinements
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
theorem right_composition (C : Finset G) (a b : G) :
    (C.map (Equiv.mulRight a).toEmbedding).map (Equiv.mulRight b).toEmbedding
      = C.map (Equiv.mulRight (a*b)).toEmbedding := by
  rw [map_map]
  congr 1
  ext x
  exact mul_assoc x a b

omit [Fintype G] in
theorem reduce_right {U V : Finset G} {a b : G}
    (h : U.map (Equiv.mulRight a).toEmbedding=V.map (Equiv.mulRight b).toEmbedding) :
    U.map (Equiv.mulRight (a*b⁻¹)).toEmbedding=V := by
  apply map_injective (Equiv.mulRight b).toEmbedding
  rwa [right_composition,inv_mul_cancel_right]

omit [Fintype G] in
theorem orbit_clears_obstacle (D F : Finset (Finset G)) (σ : Perm G)
    (stable : invariantUnderRight F) (cross : ∀ A∈D,A.map σ.toEmbedding∉F)
    (clear : ∀ g : G,g≠1 → ∀ A∈D,∀ B∈D,¬translateMatch A B (Equiv.mulRight g) σ) :
    (∀ a,Disjoint (regularCopy D σ a) F) ∧
      ∀ a b : G,a≠b → Disjoint (regularCopy D σ a) (regularCopy D σ b) := by
  constructor
  · intro a
    apply disjoint_left.mpr
    intro C hc inF
    obtain ⟨A,ha,eq⟩ := mem_regularCopy.mp hc
    have back := stable a⁻¹ C inF
    rw [←eq,right_composition,mul_inv_cancel] at back
    have id : (Equiv.mulRight (1:G)).toEmbedding=Function.Embedding.refl G := by ext x;exact mul_one x
    exact cross A ha (by simpa only [id,map_refl] using back)
  · intro a b ne
    apply disjoint_left.mpr
    intro C ha hb
    obtain ⟨A,hA,eA⟩ := mem_regularCopy.mp ha
    obtain ⟨B,hB,eB⟩ := mem_regularCopy.mp hb
    exact clear (a*b⁻¹) (fun h => ne (mul_inv_eq_one.mp h)) A hA B hB (reduce_right (eA.trans eB.symm))

def occupied (D : ℕ → Finset (Finset G)) (σ : ℕ → Perm G) (n : ℕ) : Finset (Finset G) :=
  (range n).biUnion fun i => univ.biUnion (regularCopy (D i) (σ i))

theorem mem_occupied {D : ℕ → Finset (Finset G)} {σ : ℕ → Perm G} {n : ℕ} {C : Finset G} :
    C∈occupied D σ n ↔ ∃ i<n,∃ a : G,C∈regularCopy (D i) (σ i) a := by
  simp [occupied]

theorem occupied_bounds (D : ℕ → Finset (Finset G)) (σ : ℕ → Perm G) {n k d : ℕ}
    (u : ∀ i<n,∀ A∈D i,A.card=k) (cap : ∀ i<n,(D i).card≤d) :
    (∀ C∈occupied D σ n,C.card=k) ∧ invariantUnderRight (occupied D σ n) ∧
      (occupied D σ n).card≤n*(Fintype.card G*d) := by
  refine ⟨?_,?_,?_⟩
  · intro C hc
    obtain ⟨i,hi,a,ha⟩ := mem_occupied.mp hc
    obtain ⟨A,hA,rfl⟩ := mem_regularCopy.mp ha
    simpa using u i hi A hA
  · intro b C hc
    obtain ⟨i,hi,a,ha⟩ := mem_occupied.mp hc
    obtain ⟨A,hA,rfl⟩ := mem_regularCopy.mp ha
    exact mem_occupied.mpr ⟨i,hi,a*b,mem_regularCopy.mpr ⟨A,hA,(right_composition _ a b).symm⟩⟩
  · have per (i : ℕ) (hi : i∈range n) :
        (univ.biUnion (regularCopy (D i) (σ i))).card≤Fintype.card G*d := by
      apply card_biUnion_le.trans
      simpa [regularCopy] using sum_le_sum (s:=(univ:Finset G))
        (f:=fun a => (regularCopy (D i) (σ i) a).card) (g:=fun _ => d)
        (fun a _ => by simpa [regularCopy] using cap i (mem_range.mp hi))
    apply card_biUnion_le.trans
    simpa using sum_le_sum per

def prefixDisjoint (D : ℕ → Finset (Finset G)) (σ : ℕ → Perm G) (n : ℕ) : Prop :=
  ∀ i<n,∀ j<n,∀ a b : G,(i,a)≠(j,b) →
    Disjoint (regularCopy (D i) (σ i) a) (regularCopy (D j) (σ j) b)

theorem pack_prefix (D : ℕ → Finset (Finset G)) {N k d B : ℕ}
    (sizes : ∀ i<N,∀ A∈D i,A.card=k) (cap : ∀ i<N,(D i).card≤d)
    (budget : N*(Fintype.card G*d)≤B)
    (step : ∀ i<N,∀ F : Finset (Finset G),(∀ A∈F,A.card=k) → invariantUnderRight F → F.card≤B →
      ∃ τ : Perm G,(∀ a,Disjoint (regularCopy (D i) τ a) F) ∧
        ∀ a b : G,a≠b → Disjoint (regularCopy (D i) τ a) (regularCopy (D i) τ b)) :
    ∃ σ : ℕ → Perm G,prefixDisjoint D σ N := by
  have pack (n : ℕ) (hn : n≤N) : ∃ σ : ℕ → Perm G,prefixDisjoint D σ n := by
    induction n with
    | zero => exact ⟨fun _ => 1,by intro i hi;omega⟩
    | succ n ih =>
      obtain ⟨σ,ok⟩ := ih (by omega)
      obtain ⟨u,stable,card⟩ := occupied_bounds D σ (n:=n)
        (fun i hi => sizes i (by omega)) (fun i hi => cap i (by omega))
      obtain ⟨τ,cross,clear⟩ := step n (by omega) _ u stable (card.trans ((Nat.mul_le_mul_right _ (by omega : n≤N)).trans budget))
      let s := Function.update σ n τ
      have old (i : ℕ) (hi : i<n) : s i=σ i := Function.update_of_ne hi.ne ..
      have fresh : s n=τ := Function.update_self ..
      have apart (i : ℕ) (hi : i<n) (a b : G) : Disjoint (regularCopy (D i) (σ i) a) (regularCopy (D n) τ b) := by
        apply disjoint_left.mpr
        intro C c1 c2
        exact disjoint_left.mp (cross b) c2 (mem_occupied.mpr ⟨i,hi,a,c1⟩)
      refine ⟨s,?_⟩
      intro i hi j hj a b ne
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with oi|rfl <;>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with oj|rfl
      · simpa only [old i oi,old j oj] using ok i oi j oj a b ne
      · simpa only [old i oi,fresh] using apart i oi a b
      · simpa only [old j oj,fresh] using (apart j oj b a).symm
      · simpa only [fresh] using clear a b (fun eq => ne (by rw [eq]))
  exact pack N le_rfl

#print axioms orbit_clears_obstacle
#print axioms occupied_bounds
#print axioms pack_prefix
end
end Erdos722.ResilientOrbits
