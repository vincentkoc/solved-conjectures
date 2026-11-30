import Green17IndependentPolynomialBlocks
import Green17PolynomialPrefixMap

/-! # The exact minimum local count for a prescribed list of degree budgets -/

namespace Green17SharpFibreSpectrum

open Finset MvPolynomial Green17PolynomialColourDirections Green17OrderedDirectionCount
open Green17PointwisePolynomialCertificates Green17LocalDirectionMinimum Green17PolynomialPrefixMap

variable {J : Type*} [Fintype J] (k : J → ℕ)

noncomputable def zeroFibre {n : ℕ} (p : J → MvPolynomial (Fin n) (ZMod 3)) : Finset (Fin n → ZMod 3) :=
  univ.filter fun x => ∀ j, eval x (p j)=0

theorem zero_colours {n : ℕ} (p : J → MvPolynomial (Fin n) (ZMod 3)) : ByColours (zeroFibre p) p := by
  intro x hx y hy
  exact mem_filter.mpr ⟨mem_univ _,fun j => (hy j).trans ((mem_filter.mp hx).2 j)⟩

theorem lower {n : ℕ} {A : Finset (Fin n → ZMod 3)} (p : J → MvPolynomial (Fin n) (ZMod 3))
    (deg : ∀ j, (p j).totalDegree ≤ k j) (col : ByColours A p) {x} (hx : x ∈ A) :
    2^(n-cost k) ≤ (good A x).card := by
  obtain ⟨w,hw,h0,valid⟩ := certificate p k deg col x hx
  exact cardinal_bound hx (at_point hw h0 valid)

theorem sharp_at_origin (n : ℕ) : ∃ p : J → MvPolynomial (Fin n) (ZMod 3),
    (∀ j, (p j).totalDegree ≤ k j) ∧ (∀ j, eval 0 (p j)=0) ∧
    (good (zeroFibre p) 0).card=2^(n-cost k) := by
  classical
  obtain ⟨q,hq,h0,only⟩ := Green17IndependentPolynomialBlocks.blocks k
  let H := cost k
  let p (j : J) := resize n H (q j)
  have deg (j) : (p j).totalDegree ≤ k j := (Green17PolynomialPrefixMap.degree_le ..).trans (hq j)
  have z (j) : eval 0 (p j)=0 := (at_zero ..).trans (h0 j)
  refine ⟨p,deg,z,le_antisymm ?_ (lower k p deg (zero_colours p) (mem_filter.mpr ⟨mem_univ _,z⟩))⟩
  apply tail_bound
  intro b hb
  have a := (mem_filter.mp hb).2.1
  have c := (mem_filter.mp hb).2.2
  rw [zero_add] at a
  rw [zero_add,twice] at c
  apply only
  intro j
  have a' := (mem_filter.mp a).2 j
  have c' := (mem_filter.mp c).2 j
  change eval (dir b) (resize n H (q j))=0 at a'
  change eval (-dir b) (resize n H (q j))=0 at c'
  rw [evaluation] at a' c'
  simpa only [dir_prefix,neg_prefix] using And.intro a' c'

def counts (n : ℕ) : Set ℕ :=
  {s | ∃ (A : Finset (Fin n → ZMod 3)) (p : J → MvPolynomial (Fin n) (ZMod 3)) (x : Fin n → ZMod 3),
    (∀ j, (p j).totalDegree ≤ k j) ∧ ByColours A p ∧ x ∈ A ∧ (good A x).card=s}

/-- Minimize over all polynomial maps of the indicated degrees, all unions
of their fibres and all starting points in those unions. Zero is included. -/
theorem minimum (n : ℕ) : IsLeast (counts k n) (2^(n-cost k)) := by
  obtain ⟨p,hd,hz,hs⟩ := sharp_at_origin k n
  refine ⟨⟨zeroFibre p,p,0,hd,zero_colours p,mem_filter.mpr ⟨mem_univ _,hz⟩,hs⟩,?_⟩
  rintro s ⟨A,f,x,hf,hA,hx,rfl⟩
  exact lower k f hf hA hx


theorem ordered_lower {n : ℕ} {A : Finset (Fin n → ZMod 3)} (p : J → MvPolynomial (Fin n) (ZMod 3))
    (deg : ∀ j, (p j).totalDegree ≤ k j) (hA : ByColours A p) :
    A.card*(2^(n-cost k)-1) ≤ Green17.numRestrictedAPs A := by
  have h : A.card*2^(n-cost k) ≤ Green17.numRestrictedAPs A+A.card := calc
    _ = ∑ _x ∈ A, 2^(n-cost k) := by simp
    _ ≤ ∑ x ∈ A, (good A x).card := sum_le_sum (fun x hx => lower k p deg hA hx)
    _ = _ := full_count A
  rw [Nat.mul_sub,Nat.mul_one]
  omega

end Green17SharpFibreSpectrum

#print axioms Green17SharpFibreSpectrum.zeroFibre
#print axioms Green17SharpFibreSpectrum.zero_colours
#print axioms Green17SharpFibreSpectrum.lower
#print axioms Green17SharpFibreSpectrum.sharp_at_origin
#print axioms Green17SharpFibreSpectrum.counts
#print axioms Green17SharpFibreSpectrum.minimum
#print axioms Green17SharpFibreSpectrum.ordered_lower
