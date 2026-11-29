import Green51LinearFibrePartners

/-! # Cardinalities at which a second root orbit is impossible -/

open scoped Pointwise

namespace Green51RootSizeSieve

open Finset Green50Downsets Green51OneHoleRoots Green51FibreGraphs Green51BoundaryPairs
open Green51PossibleRootFibres Green51ReciprocalLabels
open scoped Classical Pointwise

def Exceptional (k : ℕ) : Prop := ¬ ∃ (n : ℕ) (B : Finset (Cube n)) (u : Cube n)
    (A : Finset (ZMod 2 × Cube n)), B.card=k ∧ u≠0 ∧ B+B=univ.erase u ∧ A+A=modified B ∧ A.card<k+1

def small : Finset ℕ := {1,2,3,5,6,7,9}

theorem card_small : small.card=7 := by decide

theorem admissible_or_small {k : ℕ} (hk : 0<k) : Allowed k ∨ k∈small := by
  simp [small,Allowed]; omega

theorem divisors_small {s d : ℕ} (hs : s∈small) (dvd : d∣s) : ¬Allowed d := by
  have pos : 0<s := by simp [small] at hs; omega
  have hi := Nat.le_of_dvd pos dvd
  simp only [small,mem_insert,mem_singleton] at hs
  have top : d≤9 := by omega
  interval_cases d <;> norm_num [Allowed] at * <;> omega

theorem witnessed_product {c d : ℕ} (hc : Allowed c) (far : 40*c≤d) : ¬Exceptional (c*d) := by
  obtain ⟨n,B,u,A,nz,hole,root,cc,dd,lt⟩ := linear_partners hc far
  have eq := root_card_product nz hole root
  rw [cc,dd] at eq
  exact fun none => none ⟨n,B,u,A,eq.symm,nz,hole,root,eq.symm ▸ lt⟩

theorem obstruct_factor {k c : ℕ} (exc : Exceptional k) (divides : c∣k) (allow : Allowed c) : k<40*c^2 := by
  by_contra! h
  obtain ⟨d,rfl⟩ := divides
  have pos : 0<c := by rcases allow with rfl|rfl|h <;> omega
  have far : 40*c≤d := Nat.le_of_mul_le_mul_left (by nlinarith : c*(40*c)≤c*d) pos
  exact witnessed_product allow far exc

theorem prime_times_small {p s : ℕ} (prime : p.Prime) (hs : s∈small) : Exceptional (s*p) := by
  rintro ⟨n,B,u,A,card,nz,hole,root,less⟩
  obtain ⟨xc,yc⟩ := root_factors nz hole root (card ▸ less)
  let x := (rows A 0).card
  let y := (rows A 1).card
  have pair : x*y=s*p := (root_card_product nz hole root).trans card
  have pd : p∣x*y := pair ▸ dvd_mul_left ..
  rcases prime.dvd_mul.mp pd with l|r
  · obtain ⟨v,hv⟩ := l
    have eq : (v*y)*p=s*p := by rw [←pair,hv]; ring
    have side := Nat.mul_right_cancel prime.pos eq
    exact divisors_small hs (side ▸ dvd_mul_left y v) yc
  · obtain ⟨v,hv⟩ := r
    have eq : (x*v)*p=s*p := by rw [←pair,hv]; ring
    have side := Nat.mul_right_cancel prime.pos eq
    exact divisors_small hs (side ▸ dvd_mul_right x v) xc

end Green51RootSizeSieve

#print axioms Green51RootSizeSieve.Exceptional
#print axioms Green51RootSizeSieve.small
#print axioms Green51RootSizeSieve.card_small
#print axioms Green51RootSizeSieve.admissible_or_small
#print axioms Green51RootSizeSieve.divisors_small
#print axioms Green51RootSizeSieve.witnessed_product
#print axioms Green51RootSizeSieve.obstruct_factor
#print axioms Green51RootSizeSieve.prime_times_small
