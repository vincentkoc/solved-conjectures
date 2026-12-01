import Erdos41RadixCompletions

/-! Count the leaves of a finite radix tree from the branching at each cut. -/

open Finset Erdos41RadixCompletions

namespace Erdos41BranchingPrefixes

def children (S : Finset ℕ) (M b p : ℕ) :=
  (prefixes S (M*b)).filter (fun x => x % M = p)

def branching (S : Finset ℕ) (M b : ℕ) :=
  (prefixes S M).filter (fun p => 1 < (children S M b p).card)

theorem parent {S : Finset ℕ} {M b x : ℕ} (h : x ∈ prefixes S (M*b)) :
    x % M ∈ prefixes S M := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right M b)]
  exact mem_image_of_mem _ hv

theorem prefix_lt {S : Finset ℕ} {M p : ℕ} (pos : 0 < M) (h : p ∈ prefixes S M) : p < M := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  exact Nat.mod_lt _ pos

theorem degree_le {S : Finset ℕ} {M b p : ℕ} (mp : 0 < M) (bp : 0 < b) :
    (children S M b p).card ≤ b := by
  refine (card_le_card_of_injOn (· / M) (t:=range b) ?_ ?_).trans_eq (card_range _)
  · intro x hx
    have h := (mem_filter.mp hx).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul mp).mpr (by
      simpa only [mul_comm b M] using prefix_lt (Nat.mul_pos mp bp) h))
  · intro x hx y hy e
    have h := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have xx := Nat.mod_add_div x M
    have yy := Nat.mod_add_div y M
    change x / M = y / M at e
    rw [h,e] at xx
    omega

theorem degree_le_completions {S : Finset ℕ} {M b p : ℕ} :
    (children S M b p).card ≤ (completions S M p).card := by
  apply (card_le_card _).trans (card_image_le (s:=completions S M p) (f:=fun t => (p+M*t)%(M*b)))
  intro y hy
  obtain ⟨h,py⟩ := mem_filter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right M b)] at py
  refine mem_image.mpr ⟨x/M, mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,py⟩,rfl⟩, ?_⟩
  rw [←py,Nat.mod_add_div]

theorem layer_bound (S : Finset ℕ) {M b : ℕ} (mp : 0 < M) (bp : 0 < b) :
    (prefixes S (M*b)).card ≤ (prefixes S M).card + (b-1)*(branching S M b).card := by
  calc
    _ = ∑ p ∈ prefixes S M, (children S M b p).card := card_eq_sum_card_fiberwise (fun _ h => parent h)
    _ ≤ ∑ p ∈ prefixes S M, (1 + if 1 < (children S M b p).card then b-1 else 0) := by
      apply sum_le_sum
      intro p _
      split_ifs with h
      · have d := degree_le (S:=S) (p:=p) mp bp
        omega
      · omega
    _ = _ := by rw [sum_add_distrib,←sum_filter];simp [branching,Nat.mul_comm]

theorem window (S : Finset ℕ) {b : ℕ} (bp : 0 < b) (L : ℕ) :
    (prefixes S (b^L)).card ≤ 1 + (b-1)*∑ i ∈ range L, (branching S (b^i) b).card := by
  induction L with
  | zero =>
    have h : prefixes S 1 ⊆ {0} := by
      intro x hx
      have := prefix_lt (by decide : 0<1) hx
      simp only [mem_singleton]
      omega
    simpa using card_le_card h
  | succ L ih =>
    rw [pow_succ,sum_range_succ,Nat.mul_add]
    exact (layer_bound S (pow_pos bp L) bp).trans (by omega)

end Erdos41BranchingPrefixes
