import Green35SidonSamplingMoments
import Green35SidonBlocks

/-! The distinct unordered pairs at one sum form a matching. -/
namespace Green35SidonRounding
open Finset Green35Sidon Polynomial

def edges (U : Finset ℕ) (z : ℕ) : Finset (ℕ × ℕ) :=
  (fiber U z).filter (fun e => e.1 < e.2)

def ends (e : ℕ × ℕ) : Finset ℕ := {e.1,e.2}

private theorem edge_mem {U : Finset ℕ} {z : ℕ} {e : ℕ × ℕ} :
    e∈edges U z ↔ e.1∈U ∧ e.2∈U ∧ e.1+e.2=z ∧ e.1<e.2 := by
  simp only [edges,fiber,mem_filter,mem_product];tauto

theorem ends_sub {U : Finset ℕ} {z : ℕ} {e : ℕ × ℕ} (he : e∈edges U z) :
    ends e ⊆ U := by
  obtain ⟨ha,hb,_,_⟩ := edge_mem.mp he
  exact insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩

theorem pair_matching (U : Finset ℕ) (z : ℕ) :
    ((edges U z : Finset _) : Set (ℕ × ℕ)).PairwiseDisjoint ends := by
  rintro ⟨a,b⟩ h ⟨c,d⟩ h' ne
  obtain ⟨_,_,ab,lt⟩ := edge_mem.mp h
  obtain ⟨_,_,cd,lt'⟩ := edge_mem.mp h'
  change a+b=z at ab
  change c+d=z at cd
  change a<b at lt
  change c<d at lt'
  apply disjoint_left.mpr
  intro x hx hx'
  apply ne
  simp only [ends,mem_insert,mem_singleton] at hx hx'
  exact Prod.ext (by omega) (by omega)

theorem occupied_pairs {S U : Finset ℕ} (sub : S⊆U) (z : ℕ) :
    groupCount (edges U z) ends S = (edges S z).card := by
  unfold groupCount
  congr 1
  ext e
  simp only [mem_filter,edge_mem,ends,insert_subset_iff,singleton_subset_iff]
  constructor
  · rintro ⟨⟨_,_,eq,lt⟩,hs,ht⟩;exact ⟨hs,ht,eq,lt⟩
  · rintro ⟨a,b,eq,lt⟩;exact ⟨⟨sub a,sub b,eq,lt⟩,a,b⟩

/-- The only representation outside the two orientations of a strict pair
is the possible diagonal at the midpoint. -/
theorem fiber_le_pairs (S : Finset ℕ) (z : ℕ) :
    (fiber S z).card ≤ 2*(edges S z).card+1 := by
  let E := edges S z
  let sw := (Equiv.prodComm ℕ ℕ).toEmbedding
  have incl : fiber S z ⊆ (E ∪ E.map sw) ∪ {(z/2,z/2)} := by
    rintro ⟨a,b⟩ h
    obtain ⟨hab,eq⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    change a+b=z at eq
    rcases lt_trichotomy a b with small | same | large
    · exact mem_union_left _ (mem_union_left _ (edge_mem.mpr ⟨ha,hb,eq,small⟩))
    · apply mem_union_right _;rw [mem_singleton];exact Prod.ext (by omega) (by omega)
    · apply mem_union_left _;apply mem_union_right _
      exact mem_map.mpr ⟨(b,a),edge_mem.mpr ⟨hb,ha,by omega,large⟩,rfl⟩
  have b := (card_le_card incl).trans (card_union_le ..)
  have t := card_union_le E (E.map sw)
  rw [card_map] at t
  rw [card_singleton] at b
  change (fiber S z).card ≤ 2*E.card+1
  omega

/-- Both orientations of each strict pair occur in the square coefficient. -/
theorem pair_mean_le_square (U : Finset ℕ) (z : ℕ) (P : ℝ[X])
    (pos : ∀ i, 0 ≤ P.coeff i) :
    2*(∑ e ∈ edges U z, ∏ i ∈ ends e, P.coeff i) ≤ (P^2).coeff z := by
  let E := edges U z
  let sw := (Equiv.prodComm ℕ ℕ).toEmbedding
  let w (e : ℕ × ℕ) := P.coeff e.1*P.coeff e.2
  have eq : (∑ e ∈ E, ∏ i ∈ ends e, P.coeff i) = ∑ e ∈ E,w e := by
    apply sum_congr rfl;intro e he
    have ne := (edge_mem.mp he).2.2.2.ne
    simp [ends,w,ne]
  have rev : (∑ e ∈ E.map sw,w e) = ∑ e ∈ E,w e := by
    rw [sum_map];apply sum_congr rfl;intro e _
    exact mul_comm _ _
  have disj : Disjoint E (E.map sw) := by
    apply disjoint_left.mpr
    intro e he hre
    obtain ⟨f,hf,rfl⟩ := mem_map.mp hre
    have a := (edge_mem.mp hf).2.2.2
    have b := (edge_mem.mp he).2.2.2
    exact (not_lt_of_gt a) b
  have fit : E ∪ E.map sw ⊆ antidiagonal z := by
    intro e he
    apply HasAntidiagonal.mem_antidiagonal.mpr
    rcases mem_union.mp he with h | h
    · exact (edge_mem.mp h).2.2.1
    · obtain ⟨f,hf,rfl⟩ := mem_map.mp h
      exact (add_comm f.2 f.1).trans (edge_mem.mp hf).2.2.1
  have all := sum_le_sum_of_subset_of_nonneg (f:=w) fit (fun a _ _ => mul_nonneg (pos _) (pos _))
  rw [sum_union disj,rev] at all
  change 2*(∑ e ∈ E, ∏ i ∈ ends e, P.coeff i) ≤ _
  rw [eq,pow_two,coeff_mul,two_mul]
  exact all

#print axioms edges
#print axioms ends
#print axioms ends_sub
#print axioms pair_matching
#print axioms occupied_pairs
#print axioms fiber_le_pairs
#print axioms pair_mean_le_square
end Green35SidonRounding
