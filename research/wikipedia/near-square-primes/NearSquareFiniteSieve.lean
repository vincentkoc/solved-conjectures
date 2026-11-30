import NearSquarePeriodicBlocks
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Finite Euler products for quadratic values in progressions -/

open Finset Filter
open scoped Topology
namespace PrimesAndPerfectSquares.SquarefreeDensity

local instance (p : Nat.Primes) : NeZero (p:ℕ) := ⟨p.prop.ne_zero⟩

def value (d a n : ℕ) := (d*n+a)^2+1

def goodResidues (d a : ℕ) (p : Nat.Primes) : Finset (ZMod ((p:ℕ)^2)) :=
  univ.filter (fun x => ((d : ZMod ((p:ℕ)^2))*x+a)^2+1 ≠ 0)

theorem mem_goodResidues (d a n : ℕ) (p : Nat.Primes) :
    (n : ZMod ((p:ℕ)^2)) ∈ goodResidues d a p ↔ ¬ (p:ℕ)^2 ∣ value d a n := by
  simp only [goodResidues,mem_filter,mem_univ,true_and]
  rw [← ZMod.natCast_eq_zero_iff]
  simp [value]

noncomputable def localMass (d a : ℕ) (p : Nat.Primes) : ℝ :=
  ((goodResidues d a p).card:ℝ)/(p:ℝ)^2

noncomputable def mass (d a : ℕ) (P : Finset Nat.Primes) : ℝ := ∏ p ∈ P, localMass d a p

def level (P : Finset Nat.Primes) : ℕ := ∏ p ∈ P, (p:ℕ)^2

theorem level_pos (P : Finset Nat.Primes) : 0 < level P :=
  Finset.prod_pos fun p _ => pow_pos p.prop.pos _

def sift (d a : ℕ) (P : Finset Nat.Primes) (N : ℕ) : Finset ℕ :=
  (range N).filter fun n => ∀ p ∈ P, ¬ (p:ℕ)^2 ∣ value d a n

/-- A finite family of independent residue conditions uses a single product modulus. -/
theorem finite_residue_system (q : Nat.Primes → ℕ) (A : ∀ p, Finset (ZMod (q p)))
    (hc : Pairwise fun p r => (q p).Coprime (q r)) (P : Finset Nat.Primes) :
    ∃ S : Finset (ZMod (∏ p ∈ P, q p)), (∀ n : ℕ, (n:ZMod (∏ p ∈ P, q p)) ∈ S ↔
      ∀ p ∈ P, (n : ZMod (q p)) ∈ A p) ∧
      (S.card:ℝ)/(∏ p ∈ P, q p : ℕ) = ∏ p ∈ P, ((A p).card:ℝ)/(q p) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨univ,fun n => iff_of_true (Finset.mem_univ _) (by simp),by simp⟩
  | @insert p P hp ih =>
    obtain ⟨S,hmem,hcard⟩ := ih
    let m := ∏ r ∈ P, q r
    have hcop : (q p).Coprime m :=
      Nat.coprime_prod_right_iff.mpr fun r hr => hc (fun h => hp (h ▸ hr))
    let E := ZMod.chineseRemainder hcop
    have hlev : (∏ r ∈ insert p P, q r) = q p*m := Finset.prod_insert hp
    rw [hlev]
    refine ⟨(A p ×ˢ S).map E.symm.toEquiv.toEmbedding,?_,?_⟩
    · intro n
      have hn : E (n : ZMod (q p*m)) = ((n:ZMod (q p)),(n:ZMod m)) := map_natCast E n
      have hh : (n : ZMod (q p*m)) ∈ (A p ×ˢ S).map E.symm.toEquiv.toEmbedding ↔
          E (n : ZMod (q p*m)) ∈ A p ×ˢ S := by
        constructor
        · intro h
          obtain ⟨v,hv,hv'⟩ := Finset.mem_map.mp h
          rw [← hv']
          simpa using hv
        · intro h
          exact Finset.mem_map.mpr ⟨_,h,E.symm_apply_apply _⟩
      rw [hh,hn,Finset.mem_product,hmem,Finset.forall_mem_insert]
    · rw [Finset.prod_insert hp,Finset.card_map,Finset.card_product,Nat.cast_mul,Nat.cast_mul,← hcard]
      ring

/-- The surviving residue classes have exactly the product of the local cardinal fractions. -/
theorem finite_classes (d a : ℕ) (P : Finset Nat.Primes) :
    ∃ S : Finset (ZMod (level P)), (∀ n : ℕ, (n:ZMod (level P)) ∈ S ↔
      ∀ p ∈ P, ¬ (p:ℕ)^2 ∣ value d a n) ∧ (S.card:ℝ)/level P = mass d a P := by
  have hc : Pairwise fun p r : Nat.Primes => ((p:ℕ)^2).Coprime ((r:ℕ)^2) := by
    intro p r h
    exact ((Nat.coprime_primes p.prop r.prop).mpr (fun e => h (Subtype.ext e))).pow_left _ |>.pow_right _
  unfold level mass
  obtain ⟨S,hmem,hcard⟩ := finite_residue_system (fun p : Nat.Primes => (p:ℕ)^2) (goodResidues d a) hc P
  refine ⟨S,?_,?_⟩
  · intro n
    exact (hmem n).trans (forall_congr' fun p => forall_congr' fun _ => mem_goodResidues d a n p)
  · exact hcard.trans (Finset.prod_congr rfl fun p _ => by simp only [localMass,Nat.cast_pow])

theorem finite_density (d a : ℕ) (P : Finset Nat.Primes) :
    Tendsto (fun N : ℕ => ((sift d a P N).card : ℝ)/N) atTop (𝓝 (mass d a P)) := by
  obtain ⟨S,hmem,hd⟩ := finite_classes d a P
  let : NeZero (level P) := ⟨(level_pos P).ne'⟩
  have heq (N) : sift d a P N = periodicSet S N := by
    ext n
    simp only [sift,periodicSet,mem_filter,hmem]
  simp_rw [heq,← hd]
  exact periodic_density S

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.mem_goodResidues
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.level_pos
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.finite_residue_system
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.finite_classes
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.finite_density
