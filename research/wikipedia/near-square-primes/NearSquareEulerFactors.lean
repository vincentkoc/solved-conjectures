import NearSquareProgressionDensity

/-! # Euler factors for even inputs and coprime strides -/

open Finset Filter
open scoped Topology
namespace PrimesAndPerfectSquares.SquarefreeDensity

local instance (p : Nat.Primes) : NeZero (p:ℕ) := ⟨p.prop.ne_zero⟩

noncomputable def ordinaryFactor (p : Nat.Primes) : ℝ :=
  1-(if (p:ℕ)%4=1 then 2 else 0)/(p:ℝ)^2

theorem mass_of_roots {p : Nat.Primes} (d a : ℕ)
    (h : (univ.filter (fun x : ZMod ((p:ℕ)^2) => ((d : ZMod ((p:ℕ)^2))*x+(a : ZMod ((p:ℕ)^2)))^2+1 = 0)).card =
      (roots (p:ℕ)).card) : localMass d a p = ordinaryFactor p := by
  have hsize := Finset.card_filter_add_card_filter_not (s := (univ : Finset (ZMod ((p:ℕ)^2))))
    (fun x => ((d:ZMod ((p:ℕ)^2))*x+a)^2+1=0)
  rw [h,local_factor p.prop,card_univ,ZMod.card] at hsize
  change (if (p:ℕ)%4=1 then 2 else 0) + (goodResidues d a p).card = (p:ℕ)^2 at hsize
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  unfold localMass ordinaryFactor
  split_ifs with h4
  · rw [if_pos h4] at hsize
    have hr : (2:ℝ)+(goodResidues d a p).card=(p:ℝ)^2 := by exact_mod_cast hsize
    field_simp
    linarith
  · rw [if_neg h4,zero_add] at hsize
    have hr : ((goodResidues d a p).card:ℝ)=(p:ℝ)^2 := by exact_mod_cast hsize
    simp [hr,hp]

theorem mass_coprime {d : ℕ} (a : ℕ) (p : Nat.Primes) (hc : ¬(p:ℕ) ∣ d) :
    localMass d a p = ordinaryFactor p := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime d ((p:ℕ)^2)).mpr (p.prop.coprime_pow_of_not_dvd hc)
  let E : ZMod ((p:ℕ)^2) ≃ ZMod ((p:ℕ)^2) :=
    { toFun := fun x => ↑u*x+a
      invFun := fun y => ↑u⁻¹*(y-a)
      left_inv := fun x => by simp [← mul_assoc]
      right_inv := fun y => by simp [← mul_assoc] }
  apply mass_of_roots
  let bad := univ.filter (fun x : ZMod ((p:ℕ)^2) => ((d : ZMod ((p:ℕ)^2))*x+(a : ZMod ((p:ℕ)^2)))^2+1=0)
  have hbad : bad.map E.toEmbedding = roots p.val := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
      apply (mem_roots _).mpr
      change ((u : ZMod ((p:ℕ)^2))*x+(a : ZMod ((p:ℕ)^2)))^2+1=0
      simpa only [hu] using (Finset.mem_filter.mp hx).2
    · intro hz
      apply Finset.mem_map.mpr
      refine ⟨E.symm z, Finset.mem_filter.mpr ⟨mem_univ _,?_⟩,E.apply_symm_apply z⟩
      rw [← hu]
      change (E (E.symm z))^2+1=0
      simpa using (mem_roots _).mp hz
  exact (Finset.card_map _).symm.trans (congrArg Finset.card hbad)

theorem mass_two (d a : ℕ) : localMass d a (⟨2,Nat.prime_two⟩ : Nat.Primes) =
    ordinaryFactor ⟨2,Nat.prime_two⟩ := by
  apply mass_of_roots
  have hnone : ∀ x : ZMod 4, x^2+1 ≠ 0 := by decide
  have hset : (univ.filter (fun x : ZMod 4 => ((d:ZMod 4)*x+a)^2+1=0)) = ∅ := by
    ext x; simp [hnone]
  change (univ.filter (fun x : ZMod 4 => ((d:ZMod 4)*x+a)^2+1=0)).card = (roots 2).card
  rw [hset,Finset.card_empty,local_factor Nat.prime_two]
  decide

theorem even_odd_factors (a : ℕ) (p : Nat.Primes) : localMass 2 a p = ordinaryFactor p := by
  by_cases h : (p:ℕ)=2
  · obtain rfl : p = ⟨2,Nat.prime_two⟩ := Subtype.ext h
    exact mass_two _ _
  · exact mass_coprime a p (fun hd => h ((Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp hd))

noncomputable def eulerDensity := ⨅ K : ℕ, ∏ p ∈ cutoff K, ordinaryFactor p

theorem ordinary_mass : density 1 0 = eulerDensity := by
  unfold density eulerDensity mass
  congr 1
  funext K
  exact Finset.prod_congr rfl fun p _ => mass_coprime 0 p p.prop.not_dvd_one

theorem even_odd_mass (a : ℕ) : density 2 a = eulerDensity := by
  unfold density eulerDensity mass
  congr 1
  funext K
  exact Finset.prod_congr rfl fun p _ => even_odd_factors a p

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.mass_of_roots
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.mass_coprime
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.mass_two
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.even_odd_factors
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.ordinary_mass
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.even_odd_mass
