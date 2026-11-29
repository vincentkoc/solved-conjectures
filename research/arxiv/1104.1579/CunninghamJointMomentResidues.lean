import CunninghamMomentTupleModuli
import CunninghamPrimeSieveDistribution

/-! Joint residue tests at one ordered tuple of primes. Repetitions of
a prime impose the intersection of the corresponding tests. -/
namespace CunninghamChain.OrbitMoments
open Finset PrimeSeedSieve ElliottHalberstamConjecture
open scoped Classical
noncomputable section

def commonClasses {k : ℕ} (u : Fin k→ℕ) (B : Fin k→(q : ℕ)→Finset (ZMod q)) (q : ℕ) :=
  (univ.biUnion fun i => B i q).filter fun a => ∀ i,u i=q → a∈B i q

theorem common_iff {k : ℕ} (u : Fin k→ℕ) (B : Fin k→(q : ℕ)→Finset (ZMod q))
    {q : ℕ} (mem : q∈support u) (a : ZMod q) :
    a∈commonClasses u B q ↔ ∀ i,u i=q → a∈B i q := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · intro all
    obtain ⟨i,_,eq⟩ := mem_image.mp mem
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,all i eq⟩,all⟩

def jointWeight {k : ℕ} (u : Fin k→ℕ) (B : Fin k→(q : ℕ)→Finset (ZMod q)) : ℝ :=
  ∏ q∈support u,((commonClasses u B q).card:ℝ)/q.totient

theorem tuple_discrepancy (x k C : ℕ) (cp : 1≤C) (u : Fin k→ℕ)
    (B : Fin k→(q : ℕ)→Finset (ZMod q))
    (pr : ∀ i,(u i).Prime) (unit : ∀ i,∀ a∈B i (u i),IsUnit a)
    (size : ∀ i,(B i (u i)).card≤C) :
    |(((x.primesLE.filter fun p : ℕ => ∀ i,(p:ZMod (u i))∈B i (u i)).card):ℝ)-
      x.primeCounting*jointWeight u B| ≤ (C:ℝ)^k*E x (squarefreeModulus u) := by
  have prime (q : ℕ) (hq : q∈support u) : q.Prime := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact pr i
  have units (q : ℕ) (hq : q∈support u) (a : ZMod q) (ha : a∈commonClasses u B q) : IsUnit a := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact unit i a ((mem_filter.mp ha).2 i rfl)
  have bound := prime_residue_intersection x (support u) prime (commonClasses u B) units
  have eq : (x.primesLE.filter fun p : ℕ => ∀ q∈support u,(p:ZMod q)∈commonClasses u B q)=
      (x.primesLE.filter fun p : ℕ => ∀ i,(p:ZMod (u i))∈B i (u i)) := by
    ext p
    simp only [mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro all i
      have mem : u i∈support u := mem_image_of_mem _ (mem_univ i)
      exact (common_iff u B mem _).mp (all _ mem) i rfl
    · intro all q hq
      apply (common_iff u B hq _).mpr
      rintro i rfl
      exact all i
  rw [eq] at bound
  apply bound.trans
  have per (q : ℕ) (hq : q∈support u) : (commonClasses u B q).card≤C := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact (card_le_card (show commonClasses u B (u i)⊆B i (u i) from fun a h => (mem_filter.mp h).2 i rfl)).trans (size i)
  have cnt : (∏ q∈support u,(commonClasses u B q).card)≤C^k := by
    calc
      _ ≤ ∏ _q∈support u,C := prod_le_prod' per
      _ = C^(support u).card := by simp
      _ ≤ C^k := Nat.pow_le_pow_right (by omega) (by simpa [support] using (card_image_le (s:=univ) (f:=u)))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cnt) (E_nonneg x _ (prod_pos fun q h => (prime q h).pos))

#print axioms tuple_discrepancy
end
end CunninghamChain.OrbitMoments
