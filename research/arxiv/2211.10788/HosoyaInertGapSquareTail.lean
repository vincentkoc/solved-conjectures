import HosoyaInertOrderGap
import Erdos478IntegralMeanCalibration
import research.arxiv.«1104.1579».CunninghamPrimeSquareTails

/-! A gap at a large auxiliary prime requires a square divisor of one of
the two neighboring integers. The prime-square sieve bounds their union. -/
namespace Arxiv.«2211.10788».NormOrderGaps
open Filter Finset Real CunninghamChain HosoyaCoindexFibres PrimaryObstructions
open scoped Classical Topology
noncomputable section

def largeSquare (L p : ℕ) := ∃ hp : Fact p.Prime, 11<p ∧
  ∃ q : ℕ, q.Prime ∧ L<q ∧ q^2∣@groupSize p hp

theorem neighbor_residues {d p : ℕ} (hd : 1<d) (hp : 0<p) (h : d∣p-1 ∨ d∣p+1) :
    p%d=1 ∨ p%d=d-1 := by
  rcases h with h|h
  · left
    have e := ((Nat.modEq_iff_dvd' hp).mpr h).symm
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt hd] using e
  · right
    have z := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod,Nat.mod_eq_of_lt hd] at z
    have lb := Nat.le_of_dvd (by omega : 0<p%d+1) (Nat.dvd_of_mod_eq_zero z)
    have ub := Nat.mod_lt p (by omega : 0<d)
    omega

theorem size_signs {p d : ℕ} [Fact p.Prime] (dv : d∣groupSize p) : d∣p-1 ∨ d∣p+1 := by
  unfold groupSize at dv
  split at dv
  · exact Or.inl dv
  · exact Or.inr dv

theorem square_cover (L X : ℕ) :
    X.primesLE.filter (largeSquare L) ⊆
      largeSquareClassPrimes (fun _ => 1) 1 L (2*X) ∪
      largeSquareClassPrimes (fun q => q^2-1) 1 L (2*X) := by
  intro p mem
  obtain ⟨px,hp,big,q,qp,above,dv⟩ := mem_filter.mp mem
  let : Fact p.Prime := hp
  have pX := Nat.le_of_mem_primesLE px
  have pp := Nat.prime_of_mem_primesLE px
  have sq : q^2≤p+1 := by
    rcases size_signs dv with minus|plus
    · exact (Nat.le_of_dvd (by omega) minus).trans (by omega)
    · exact Nat.le_of_dvd (by omega) plus
  have qmem : q∈(Nat.sqrt (1*(2*X))).primesLE := Nat.mem_primesLE.mpr ⟨(Nat.le_sqrt'.mpr (by omega)),qp⟩
  have psmall : p∈range (2*X) := mem_range.mpr (by omega)
  rcases neighbor_residues (Nat.one_lt_pow (by decide : 2≠0) qp.one_lt) (by omega : 0<p) (size_signs dv) with pos|neg
  · exact mem_union_left _ (mem_filter.mpr ⟨psmall,pp,q,qmem,above,pos⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨psmall,pp,q,qmem,above,neg⟩)

def tailConstant : ℝ := 6528/(log 2/2)

theorem large_square_share {L : ℕ} (lp : 0<L) :
    ∀ᶠ X : ℕ in atTop, share (largeSquare L) X≤tailConstant/L := by
  have grow : Tendsto (fun X : ℕ => 2*X) atTop atTop := tendsto_atTop_mono (fun x => by change x≤2*x;omega) tendsto_id
  have a := grow.eventually (eventually_large_square_class_primes (fun _ => 1) 1 L lp)
  have b := grow.eventually (eventually_large_square_class_primes (fun q => q^2-1) 1 L lp)
  filter_upwards [a,b,Erdos478.MaximalWindows.chebyshev_denominator,eventually_ge_atTop 2] with X h₁ h₂ den hx
  let s := X.primesLE.filter (largeSquare L)
  let a := largeSquareClassPrimes (fun _ => 1) 1 L (2*X)
  let b := largeSquareClassPrimes (fun q => q^2-1) 1 L (2*X)
  have count : (s.card:ℝ)≤(a.card:ℝ)+(b.card:ℝ) := by
    exact_mod_cast (card_le_card (square_cover L X)).trans (card_union_le ..)
  have xp : (1:ℝ)<X := by exact_mod_cast hx
  have logP := log_pos xp
  have coeff : 0<log 2/2 := by positivity
  have piP : (0:ℝ)<X.primeCounting := pos_of_mul_pos_left ((mul_pos coeff (by linarith : (0:ℝ)<X)).trans_le den) logP.le
  have logL : log (X:ℝ) ≤ log ((2*X:ℕ):ℝ) :=
    log_le_log (by linarith) (by push_cast; linarith)
  have bound : (s.card:ℝ)*log X ≤ 6528*((X:ℝ)/L) := calc
    _ ≤ ((a.card:ℝ)+b.card)*log ((2*X:ℕ):ℝ) := mul_le_mul count logL logP.le (by positivity)
    _ = (a.card:ℝ)*log ((2*X:ℕ):ℝ)+(b.card:ℝ)*log ((2*X:ℕ):ℝ) := add_mul ..
    _ ≤ _ := by
      change (a.card:ℝ)*_≤_ at h₁
      change (b.card:ℝ)*_≤_ at h₂
      push_cast at *
      linarith only [h₁,h₂,show (2*(X:ℝ))/L=2*(X/L) by ring]
  change (s.card:ℝ)/X.primeCounting≤tailConstant/L
  apply (div_le_iff₀ piP).mpr
  apply (le_of_mul_le_mul_right (a:=log (X:ℝ)) _ logP)
  calc
    _ ≤ _ := bound
    _ ≤ tailConstant/L*(X.primeCounting*log X) := by
      calc
        _ = tailConstant/L*(log 2/2*(X:ℝ)) := by unfold tailConstant;field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left den (by dsimp [tailConstant];positivity)
    _ = _ := by ring

#print axioms square_cover
#print axioms large_square_share
end
end Arxiv.«2211.10788».NormOrderGaps
