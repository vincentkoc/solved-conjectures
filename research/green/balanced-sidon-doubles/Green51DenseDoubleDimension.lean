import Green51DenseDoubleProjection
import Green51PositiveDensityFlats
import Green51BirthdaySumsetDimension

/-! # Logarithmic flat dimension together with a nearly full quotient -/

open scoped Pointwise

open Finset Filter Green53BasisHoles
namespace Green51SidonThinning
open scoped Classical Topology
local notation "F" => ZMod 2

theorem simultaneous {n : ℕ} (hn : 16≤n) :
    ∃ A : Finset (Cube n),A.card=2^((n+1)/2) ∧ 2^n≤16*(A+A).card ∧
      Nat.log 2 n-4≤ maxCosetDim F (Cube n) (↑(A+A):Set _) ∧
      maxCosetDim F (Cube n) (↑(A+A):Set _)≤rank_cap n+3 ∧
      ∃ P : Cube n →ₗ[F] Cube (output_bits n),(A+A).image P=univ := by
  obtain ⟨A,sz,density,cap⟩ := critical_sets (show 6≤n by omega)
  exact ⟨A,sz,density,sixteenth_dimension hn _ density,cap,full_image _ density⟩

theorem critical_dimension {ε : ℝ} (hε : 0<ε) : ∀ᶠ n : ℕ in atTop,
    (Green51.guaranteedMaxCosetDim n (1/Real.sqrt ((2:ℝ)^n)):ℝ) ≤ (2+ε)*(Nat.log 2 n:ℝ) := by
  filter_upwards [eventually_ge_atTop 16,Green51BirthdayFlatBound.overhead_eventually (show 0<2*ε by positivity)] with n hn rate
  obtain ⟨A,sz,density,low,cap,proj⟩ := simultaneous hn
  have den : 1/Real.sqrt ((2:ℝ)^n)≤(A.dens:ℝ) := by
    rw [nnratCast_dens,sz]
    simpa [Cube,Fintype.card_pi] using Green51BirthdayFlatBound.square_root_comparison n
  have nat := (Green51ExponentialDensityRate.finite_bound A den).trans cap
  have real : (Green51.guaranteedMaxCosetDim n (1/Real.sqrt ((2:ℝ)^n)):ℝ)≤(rank_cap n:ℝ)+3 := by exact_mod_cast nat
  unfold rank_cap at real
  unfold Green51BirthdayFlatBound.overhead at rate
  push_cast at real rate
  nlinarith

end Green51SidonThinning

#print axioms Green51SidonThinning.simultaneous
#print axioms Green51SidonThinning.critical_dimension
