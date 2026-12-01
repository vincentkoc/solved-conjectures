import HosoyaSquareSumIndexSupport
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic

/-! Chinese remaindering of represented indices, including all prime powers
of the exact rank. A large prime of exponent one costs no restriction for
a form surjective modulo that prime. -/
namespace Arxiv.«2211.10788».FormIndexSupport
open Finset
open scoped Function

variable {ι : Type*} (F : (ι → ℕ) → ℕ)

def Compatible : Prop := ∀ {d : ℕ} {x y : ι → ℕ},
  (∀ i,x i ≡ y i [MOD d]) → F x ≡ F y [MOD d]

def Represents (d n : ℕ) : Prop := ∃ x, F x ≡ n [MOD d]

theorem represents_of_dvd {d D n : ℕ} (dv : d∣D) :
    Represents F D n → Represents F d n :=
  fun ⟨x,h⟩ => ⟨x,h.of_dvd dv⟩

theorem represents_iff_prime_powers (compat : Compatible F) {m n : ℕ} (mp : 0 < m) :
    Represents F m n ↔ ∀ q∈m.primeFactors,Represents F (q^m.factorization q) n := by
  classical
  constructor
  · intro hit q _
    exact represents_of_dvd F (Nat.ordProj_dvd m q) hit
  · intro localHits
    let d (q : ℕ) := q^m.factorization q
    let l := m.primeFactors.toList
    have cop : l.Pairwise (Nat.Coprime on d) := by
      apply List.Nodup.pairwise_of_forall_ne (Finset.nodup_toList _)
      intro q hq r hr ne
      exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (by simpa [l] using hq))
        (Nat.prime_of_mem_primeFactors (by simpa [l] using hr)) ne
    let a (q : ℕ) : ι → ℕ :=
      if h : q∈m.primeFactors then Classical.choose (localHits q h) else fun _ => 0
    have ha (q : ℕ) (hq : q∈l) : F (a q) ≡ n [MOD d q] := by
      have hm : q∈m.primeFactors := by simpa [l] using hq
      simpa only [a,dif_pos hm] using Classical.choose_spec (localHits q hm)
    let x (i : ι) := (Nat.chineseRemainderOfList (fun q => a q i) d l cop).val
    refine ⟨x,?_⟩
    have size : (l.map d).prod=m := by
      simpa [l,d] using (Nat.prod_primeFactors_pow_factorization mp.ne').symm
    rw [←size]
    apply (Nat.modEq_list_map_prod_iff cop).mpr
    intro q hq
    exact (compat (fun i => (Nat.chineseRemainderOfList (fun q => a q i) d l cop).property q hq)).trans (ha q hq)

def twoSquares (x : Bool → ℕ) := x false ^ 2 + x true ^ 2

theorem twoSquares_compatible : Compatible twoSquares :=
  fun h => ((h false).pow 2).add ((h true).pow 2)

theorem twoSquares_surjects {p : ℕ} (pr : p.Prime) (n : ℕ) : Represents twoSquares p n := by
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨a,b,_,_,eq⟩ := Nat.sq_add_sq_modEq p n
  exact ⟨fun t => if t then b else a,eq⟩

#print axioms represents_iff_prime_powers
#print axioms twoSquares_surjects
end Arxiv.«2211.10788».FormIndexSupport
