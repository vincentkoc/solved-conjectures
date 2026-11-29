import HosoyaFifthTowerFirstFailure

/-! Consecutive fifth-power tests partition their union by the first lost target root. -/
namespace Arxiv.«2211.10788».FifthTower
open Polynomial Finset DicksonDivisors PrimaryObstructions
open scoped Classical

def five : Nat.Primes := ⟨5,Nat.prime_five⟩
def trunc (r p : ℕ) : Prop := boundedFailure {five} r p

private theorem trunc_iff {r p : ℕ} :
    trunc r p ↔ ∃ e, 0<e ∧ e≤r ∧ fails (5^e) p := by
  constructor
  · rintro ⟨l,hl,e,h⟩
    obtain rfl := Finset.mem_singleton.mp hl
    exact ⟨e,h⟩
  · rintro ⟨e,h⟩
    exact ⟨five,Finset.mem_singleton_self _,e,h⟩

private theorem descends {p i j : ℕ} (h : i≤j) (x : ZMod p) :
    ∃ y : ZMod p, D (5^i) y=D (5^j) x := by
  obtain ⟨t,ht⟩ := pow_dvd_pow 5 h
  exact ⟨D t x,(compose (5^i) t x).symm.trans (by rw [←ht])⟩

theorem first_disjoint {p r : ℕ} (h : firstFailure r p) : ¬trunc r p := by
  rintro old
  obtain ⟨e,_,le,_,missing⟩ := trunc_iff.mp old
  obtain ⟨y,hy⟩ := h.2
  obtain ⟨x,hx⟩ := descends le y
  exact missing ⟨x,hx ▸ hy⟩

theorem trunc_succ {p r : ℕ} [pr : Fact p.Prime] (hp : 11<p) :
    trunc (r+1) p ↔ trunc r p ∨ firstFailure r p := by
  constructor
  · intro hit
    by_cases old : trunc r p
    · exact Or.inl old
    right
    obtain ⟨e,he,le,h⟩ := trunc_iff.mp hit
    have gt : r<e := by by_contra! short; exact old (trunc_iff.mpr ⟨e,he,short,h⟩)
    have eq : e=r+1 := by omega
    subst e
    refine ⟨h,?_⟩
    cases r with
    | zero =>
      have nz : (11:ZMod p)≠0 := by
        exact_mod_cast (ZMod.natCast_eq_zero_iff 11 p).not.mpr (fun d => (Nat.le_of_dvd (by decide) d).not_gt hp)
      exact ⟨27/11,by simp [D,dickson_one]; field_simp⟩
    | succ r =>
      by_contra missing
      apply old
      refine trunc_iff.mpr ⟨r+1,Nat.succ_pos _,le_rfl,?_,missing⟩
      obtain ⟨x,hx⟩ := h.1
      obtain ⟨y,hy⟩ := descends (Nat.le_succ (r+1)) x
      exact ⟨y,hy.trans hx⟩
  · rintro (old|fresh)
    · exact bounded_mono (Nat.le_succ r) old
    · exact trunc_iff.mpr ⟨r+1,Nat.succ_pos _,le_rfl,fresh.1⟩

theorem trunc_zero (p : ℕ) : ¬ trunc 0 p := by simp [trunc_iff]

#print axioms trunc_succ
#print axioms first_disjoint
end Arxiv.«2211.10788».FifthTower
