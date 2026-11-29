import HosoyaDicksonTracePeriod

/-! A deeper prime-power obstruction requires the observation prime to be
one of two residue classes at the next level. -/
namespace Arxiv.«2211.10788».PrimaryObstructions
open Finset DicksonDivisors
open scoped Classical

def fails (k p : ℕ) : Prop :=
  (∃ x : ZMod p, D k x = -3) ∧ ¬∃ y : ZMod p, 11 * D k y = 27

def boundedFailure (s : Finset Nat.Primes) (r p : ℕ) : Prop :=
  ∃ l∈s, ∃ e, 0 < e ∧ e ≤ r ∧ fails (l.val^e) p

def towerFailure (s : Finset Nat.Primes) (p : ℕ) : Prop :=
  ∃ l∈s, ∃ e, 0 < e ∧ fails (l.val^e) p

theorem bounded_mono {s : Finset Nat.Primes} {r n p : ℕ} (hr : r ≤ n)
    (h : boundedFailure s r p) : boundedFailure s n p := by
  obtain ⟨l,hl,e,he,her,H⟩ := h
  exact ⟨l,hl,e,he,her.trans hr,H⟩

theorem bounded_le_tower {s : Finset Nat.Primes} {r p : ℕ} (h : boundedFailure s r p) :
    towerFailure s p := by
  obtain ⟨l,hl,e,he,_,H⟩ := h
  exact ⟨l,hl,e,he,H⟩

theorem fails_excludes {k p : ℕ} (hp : p.Prime) (h : fails k p) :
    (∀ n, ¬p ∣ lucasFibonacciSum n) ∧ (∀ n, ¬p ∣ lowerNeighborAtAddTwo n) := by
  let : Fact p.Prime := ⟨hp⟩
  have missing : ¬∃ n, p ∣ lucasFibonacciSum n :=
    fun hit => h.2 ((preimage_tests_iff p).mpr hit k h.1)
  exact ⟨fun n hn => missing ⟨n,hn⟩, fun n hn => missing ((same_prime_support p).mpr ⟨n,hn⟩)⟩

private theorem prime_power_dvd_period {p : ℕ} (hp : p.Prime) (l : Nat.Primes) (j : ℕ) :
    l.val^j ∣ period p ↔ l.val^j ∣ p-1 ∨ l.val^j ∣ p+1 := by
  have hm : p-1 ≠ 0 := by have := hp.one_lt; omega
  have hn : p+1 ≠ 0 := by omega
  rw [l.property.pow_dvd_iff_le_factorization (period_pos hp).ne',
    l.property.pow_dvd_iff_le_factorization hm,l.property.pow_dvd_iff_le_factorization hn,
    period,Nat.factorization_lcm hm hn,Finsupp.sup_apply]
  exact le_max_iff

/-- For every prime individually, the truncated union already detects all
levels unless the next power divides one of the two possible torus orders. -/
theorem escape_classes {s : Finset Nat.Primes} {r p : ℕ} (hr : 0 < r) (hp : p.Prime)
    (h : towerFailure s p) (ht : ¬boundedFailure s r p) :
    ∃ l∈s, l.val^(r+1) ∣ p-1 ∨ l.val^(r+1) ∣ p+1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨l,hl,e,he,source,missing⟩ := h
  refine ⟨l,hl,(prime_power_dvd_period hp l (r+1)).mp ?_⟩
  by_contra stop
  have long : r < e := by
    by_contra! short
    exact ht ⟨l,hl,e,he,short,source,missing⟩
  obtain ⟨x,hx⟩ := source
  have root : ∃ z : ZMod p, D (l.val^r) z = -3 := by
    obtain ⟨t,ht⟩ := pow_dvd_pow l.val long.le
    exact ⟨D t x,(compose (l.val^r) t x).symm.trans (ht ▸ hx)⟩
  have target : ∃ z : ZMod p, 11 * D (l.val^r) z = 27 := by
    by_contra absent
    exact ht ⟨l,hl,r,hr,le_rfl,root,absent⟩
  obtain ⟨z,hz⟩ := target
  obtain ⟨y,hy⟩ := image_stabilizes (e:=e) l.property stop z
  exact missing ⟨y,hy ▸ hz⟩

#print axioms fails_excludes
#print axioms escape_classes
end Arxiv.«2211.10788».PrimaryObstructions
