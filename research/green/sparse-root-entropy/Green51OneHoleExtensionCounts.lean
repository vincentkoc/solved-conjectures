import Green51OneHoleExtensions
import Green51SparseAttainingRows

/-! # Counting arbitrary extensions of one-hole seeds at every fixed outside size -/

open scoped Pointwise

namespace Green51SparseRootEntropy
open Finset Green51ExceptionalRoots Green51OneHoleRoots Green51BoundaryPairs Green51SparseRootExamples Module
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem interval_count {α : Type*} [DecidableEq α] {B J : Finset α} (inc : B⊆J) {k : ℕ}
    (enough : B.card≤ k) (F : Finset (Finset α))
    (accept : ∀ T : Finset α, B⊆T → T⊆J → T.card=k → T∈F) :
    (J.card-B.card).choose (k-B.card) ≤ F.card := by
  let choices := (J \ B).powersetCard (k-B.card)
  have counts : choices.card=(J.card-B.card).choose (k-B.card) := by simp [choices,card_sdiff_of_subset inc]
  rw [←counts]
  have dis {T : Finset α} (h : T∈choices) : Disjoint B T :=
    disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp ((mem_powersetCard.mp h).1 hy)).2 hx)
  apply card_le_card_of_injOn (fun T : Finset α => B∪T)
  · intro T ht
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    apply accept _ subset_union_left (union_subset inc (sub.trans sdiff_subset))
    rw [card_union_of_disjoint (dis ht),sz]
    omega
  · intro T ht U hu eq
    ext x
    by_cases hx : x∈B
    · simp only [disjoint_left.mp (dis ht) hx,disjoint_left.mp (dis hu) hx]
    · simpa only [mem_union,hx,false_or] using Finset.ext_iff.mp eq x

theorem population_from_seed {B : Finset V} {u : V} (nu : u≠0) (hole : B+B=univ.erase u) {k : ℕ}
    (hk : B.card≤ k) :
    (Fintype.card V/2-B.card).choose (k-B.card) ≤ (uniqueRows V k).card := by
  have miss : u∉B+B := by rw [hole]; simp
  obtain ⟨J,inc,avoid,sz⟩ := maximal_row nu miss
  rw [←sz,show 2*J.card/2=J.card by omega]
  apply interval_count inc hk
  intro T l r ht
  exact ht ▸ one_hole_mem nu (monotone_hole hole avoid l r)

theorem two_counts {n : ℕ} (large : 10≤ n) (dim : finrank (ZMod 2) V=n+3) :
    let m := 2^n
    ∃ s : ℕ, s^2 ≤ 576*m ∧
      (∀ d, s≤ d → 1< d → (m-s).choose (d-s) ≤ (attainingRows V d).card) ∧
      ∀ k, 4*(s+2)≤ k → (4*m-4*(s+2)).choose (k-4*(s+2)) ≤ (uniqueRows V k).card := by
  dsimp only
  obtain ⟨s,small,all⟩ := dyadic_attaining_count (by omega) dim
  refine ⟨s,small,all,?_⟩
  have mlarge : 1024≤2^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) large
  have room : s+2≤2^n := by
    by_contra! neg
    have l : 1000≤ s := by omega
    nlinarith [Nat.mul_le_mul_right s l]
  have cardV : Fintype.card V=8*2^n := by
    rw [Module.card_eq_pow_finrank (K:=ZMod 2),dim,ZMod.card,pow_add]
    ring
  obtain ⟨B,hB⟩ := card_pos.mp ((Nat.choose_pos (Nat.sub_le_sub_right room s)).trans_le (all (s+2) (by omega) (by omega)))
  obtain ⟨irr,_⟩ := mem_filter.mp hB
  obtain ⟨one,_⟩ := mem_filter.mp irr
  obtain ⟨sz,u,nu,hole⟩ := unique_rows_data (by omega : 0 < 4*(s+2)) (by omega) B one
  intro k hk
  have bound := population_from_seed nu hole (show B.card≤ k by rwa [sz])
  rwa [sz,cardV,show 8*2^n/2=4*2^n by omega] at bound

end Green51SparseRootEntropy

#print axioms Green51SparseRootEntropy.interval_count
#print axioms Green51SparseRootEntropy.population_from_seed
#print axioms Green51SparseRootEntropy.two_counts
