import Green74SquareSitePacking
import Green74QuadraticRootFamily
import Green74AffineChartAverage

/-! A quintic extension gives a quadratic-size set in the one-based prime grid. -/

namespace Green74QuinticAffineGrid

open Finset Module

/-- For every odd prime, at least `(p-1)²` integer grid points with no five
in a real affine plane. -/
theorem prime_grid (p : ℕ) [Fact p.Prime] (hp : 2 < p) :
    ∃ A ⊆ Fintype.piFinset (fun _ : Fin 4 => Icc 1 p),
      (p-1)^2 ≤ A.card ∧ Green74.NoFiveCoplanar A := by
  classical
  let K := ZMod p
  let F := GaloisField p 5
  letI : Fintype F := Fintype.ofFinite _
  have dim : finrank K F = 5 := GaloisField.finrank p (by decide)
  let pb := Field.powerBasisOfFiniteOfSeparable K F
  have gen : 5 ≤ (minpoly K pb.gen).natDegree := by rw [pb.natDegree_minpoly,←pb.finrank,dim]
  have two : (2:K) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  obtain ⟨X,nz,site,sep⟩ := Green74QuadraticRootFamily.exists_family dim pb.gen gen two
  let initial : F ≃ₗ[K] K × (Fin 4 → K) := LinearEquiv.ofFinrankEq _ _ (by simp [dim])
  obtain ⟨e,num⟩ := Green74AffineChartAverage.chart initial X nz
  let G := univ.filter (fun i => (e (X i)).1 ≠ 0)
  have good (i : G) : (e (X i)).1 ≠ 0 := (mem_filter.mp i.2).2
  obtain ⟨y,inj,sites⟩ := Green74NormalizedSquareSites.normalize e (fun i : G => X i)
    good (fun i => site i) (fun i j ne => sep i j (fun h => ne (Subtype.ext h)))
  obtain ⟨A,grid,card,cap⟩ := Green74SquareSitePacking.packing dim gen two e y inj sites
  refine ⟨A,grid,?_,cap⟩
  rw [card,Fintype.card_coe]
  simpa only [K,ZMod.card] using num

end Green74QuinticAffineGrid

#print axioms Green74QuinticAffineGrid.prime_grid
