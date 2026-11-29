import Green33RecoveryEntropy

/-! Matchings of distinct pairs with a prescribed quotient sum. -/
open Finset
open scoped BigOperators
namespace Green33LiftRecovery
variable {V C : Type*} [DecidableEq V] [AddCommGroup C] [DecidableEq C]

def pairs (B : Finset V) (l : V → C) (c : C) :=
  (B.powersetCard 2).filter fun p => ∑ a ∈ p,l a=c

def vertices (B : Finset V) (l : V → C) (c : C) := (pairs B l c).biUnion id

theorem pair_at {B : Finset V} {l : V → C} {c : C} {p : Finset V} {a : V}
    (hp : p∈pairs B l c) (ha : a∈p) :
    ∃ b∈B, a≠b ∧ p={a,b} ∧ l a+l b=c := by
  obtain ⟨mem,eq⟩ := mem_filter.mp hp
  obtain ⟨sub,two⟩ := mem_powersetCard.mp mem
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp two
  have sum : l i+l j=c := by simpa only [sum_pair ne] using eq
  rcases mem_insert.mp ha with rfl|same
  · exact ⟨j,sub (by simp),ne,rfl,sum⟩
  · obtain rfl := mem_singleton.mp same
    exact ⟨i,sub (by simp),ne.symm,pair_comm ..,(add_comm ..).trans sum⟩

theorem vertex_iff {B : Finset V} {l : V → C} {c : C} {a : V} :
    a∈vertices B l c ↔ a∈B ∧ ∃ b∈B, a≠b ∧ l a+l b=c := by
  constructor
  · intro ha
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp ha
    obtain ⟨b,hb,ne,rfl,eq⟩ := pair_at hp h
    exact ⟨(mem_powersetCard.mp (mem_filter.mp hp).1).1 (by simp),b,hb,ne,eq⟩
  · rintro ⟨ha,b,hb,ne,eq⟩
    refine mem_biUnion.mpr ⟨{a,b},mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,by simp [ne]⟩,by simpa [ne] using eq⟩,by simp⟩
    exact insert_subset ha (singleton_subset_iff.mpr hb)

theorem pairwise_matching (B : Finset V) (l : V → C) (one : Set.InjOn l B) (c : C) :
    ((pairs B l c : Finset _):Set (Finset V)).PairwiseDisjoint id := by
  intro p hp q hq ne
  apply disjoint_left.mpr
  intro a ap aq
  obtain ⟨b,hb,_,eq,bv⟩ := pair_at hp ap
  obtain ⟨d,hd,_,eq',dv⟩ := pair_at hq aq
  have bd := one hb hd (add_left_cancel (bv.trans dv.symm))
  exact ne (by rw [eq,eq',bd])

theorem vertex_count (B : Finset V) (l : V → C) (one : Set.InjOn l B) (c : C) :
    (vertices B l c).card=(pairs B l c).card*2 := by
  rw [vertices,card_biUnion (pairwise_matching _ _ one _)]
  calc
    _ = ∑ _p ∈ pairs B l c,2 := sum_congr rfl fun p hp => (mem_powersetCard.mp (mem_filter.mp hp).1).2
    _ = _ := by simp

theorem incident_degree (R : Finset C) (B : Finset V) (l : V → C) (a : V) :
    (incident R (vertices B l) a).card ≤ B.card := by
  have sub : incident R (vertices B l) a ⊆ B.image (fun b => l a+l b) := by
    intro c hc
    obtain ⟨_,b,hb,_,eq⟩ := vertex_iff.mp (mem_filter.mp hc).2
    exact mem_image.mpr ⟨b,hb,eq⟩
  exact (card_le_card sub).trans card_image_le

/-- Number of possible partner pairs when two different vertices
participate in one row. -/
def partners (B : Finset V) (l : V → C) (x : C) :=
  B.filter fun b => l b+x ∈ B.image l

theorem shared_bound (R : Finset C) (B : Finset V) (l : V → C) (a z : V) :
    ((incident R (vertices B l) a).filter fun c => z∈vertices B l c).card ≤
      (partners B l (l a-l z)).card := by
  have sub : ((incident R (vertices B l) a).filter fun c => z∈vertices B l c) ⊆
      (partners B l (l a-l z)).image (fun b => l a+l b) := by
    intro c hc
    obtain ⟨ia,iz⟩ := mem_filter.mp hc
    obtain ⟨_,b,hb,_,eq⟩ := vertex_iff.mp (mem_filter.mp ia).2
    obtain ⟨_,w,hw,_,ev⟩ := vertex_iff.mp iz
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,mem_image.mpr ⟨w,hw,by rw [←ev] at eq; linear_combination (norm := abel) -eq⟩⟩,eq⟩
  exact (card_le_card sub).trans card_image_le

theorem clash_bound (R : Finset C) (B : Finset V) (l : V → C) (one : Set.InjOn l B)
    (D : ℕ) (cap : ∀ x≠0,(partners B l x).card≤D)
    (a : V) (c : C) (hc : c∈incident R (vertices B l) a) :
    clash R (vertices B l) a c ≤ ((vertices B l c).erase a).card*D := by
  classical
  let E := vertices B l
  let Z := (E c).erase a
  let N (z : V) := (incident R E a).filter fun d => z∈E d
  have sub : ((incident R E a).filter fun d => ¬Disjoint ((E c).erase a) ((E d).erase a)) ⊆
      Z.biUnion N := by
    intro d hd
    obtain ⟨hd,no⟩ := mem_filter.mp hd
    obtain ⟨z,hh⟩ := not_disjoint_iff_nonempty_inter.mp no
    obtain ⟨hz,hz'⟩ := mem_inter.mp hh
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hd,mem_of_mem_erase hz'⟩⟩
  have za := (vertex_iff.mp (mem_filter.mp hc).2).1
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _z∈Z,D := by
      apply sum_le_sum
      intro z hz
      have zb := (vertex_iff.mp (mem_of_mem_erase hz)).1
      exact (shared_bound R B l a z).trans (cap _ (fun eq => (ne_of_mem_erase hz) (one zb za (sub_eq_zero.mp eq).symm)))
    _ = _ := by simp [Z,E]
#print axioms pairwise_matching
#print axioms vertex_count
#print axioms shared_bound
#print axioms clash_bound
end Green33LiftRecovery
