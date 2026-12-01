import FormalConjectures.ErdosProblems.«41»

/-! Distinct branching prefixes cannot share their completion set in a
set with unique unordered pair sums. The pinned triple condition implies
the same obstruction by padding both sums. -/

open Finset Erdos41

namespace Erdos41RadixCompletions

theorem pair_of_triple {A : Set ℕ} (h : NtupleCondition A 3) : NtupleCondition A 2 := by
  intro I J hi hj ci cj eq
  obtain ⟨v,hv⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < I.card)
  have hh : v ::ₘ I = v ::ₘ J := h _ _ (by simpa [Multiset.mem_cons] using
    (show ∀ i, i = v ∨ i ∈ I → i ∈ A from fun i hi' => hi'.elim (fun e => e ▸ hi v hv) (hi i)))
    (by simpa [Multiset.mem_cons] using
      (show ∀ i, i = v ∨ i ∈ J → i ∈ A from fun i hi' => hi'.elim (fun e => e ▸ hi v hv) (hj i)))
    (by simp [ci]) (by simp [cj]) (by simp [eq])
  simpa using hh

theorem pair_member {A : Set ℕ} (h : NtupleCondition A 2) {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (e : a+b=c+d) : a=c ∨ a=d := by
  have same : ({a,b} : Multiset ℕ) = {c,d} := h _ _
    (by simpa using And.intro ha hb) (by simpa using And.intro hc hd)
    (by simp) (by simp) (by simpa using e)
  have mem : a ∈ ({c,d} : Multiset ℕ) := same ▸ (by simp : a ∈ ({a,b} : Multiset ℕ))
  simpa using mem

theorem rectangle {A : Set ℕ} (sidon : NtupleCondition A 2) {M p q t u : ℕ}
    (hM : 0 < M) (pq : p ≠ q) (tu : t ≠ u)
    (pt : p+M*t ∈ A) (pu : p+M*u ∈ A) (qt : q+M*t ∈ A) (qu : q+M*u ∈ A) : False := by
  rcases pair_member sidon pt qu pu qt (by ring) with e | e
  · have ee : M*t = M*u := by omega
    exact tu (Nat.eq_of_mul_eq_mul_left hM ee)
  · exact pq (by omega)

def prefixes (S : Finset ℕ) (M : ℕ) : Finset ℕ := S.image (· % M)

def completions (S : Finset ℕ) (M p : ℕ) : Finset ℕ :=
  (S.filter (fun x => x % M = p)).image (· / M)

theorem mem_completions {S : Finset ℕ} {M p t : ℕ} (hp : p < M) :
    t ∈ completions S M p ↔ p+M*t ∈ S := by
  constructor
  · intro ht
    obtain ⟨x,hx,h⟩ := mem_image.mp ht
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    rwa [←h, ←he, Nat.mod_add_div]
  · intro h
    apply mem_image.mpr
    refine ⟨p+M*t, mem_filter.mpr ⟨h, ?_⟩, ?_⟩
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
    · simp [Nat.add_mul_div_left _ _ (by omega : 0 < M), Nat.div_eq_of_lt hp]

theorem shared_completion {A : Set ℕ} (sidon : NtupleCondition A 2)
    {S : Finset ℕ} (sub : (S : Set ℕ) ⊆ A) {M p q : ℕ} (hp : p < M) (hq : q < M)
    (same : completions S M p = completions S M q)
    (many : 1 < (completions S M p).card) : p = q := by
  by_contra pq
  obtain ⟨t,ht,u,hu,tu⟩ := Finset.one_lt_card.mp many
  exact rectangle sidon (Nat.zero_lt_of_lt hp) pq tu (sub ((mem_completions hp).mp ht))
    (sub ((mem_completions hp).mp hu)) (sub ((mem_completions hq).mp (same ▸ ht)))
    (sub ((mem_completions hq).mp (same ▸ hu)))

end Erdos41RadixCompletions
