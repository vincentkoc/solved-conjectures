import Green51PairedMultiplicitySteps

/-! # Mirrored one-point changes at complementary densities -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers
open scoped Classical
namespace Green51AffineMultiplicity

theorem reflection_identity {n k b : ℕ} (hk : k ≤ 2^n) :
    capacity n k b+2^n = 2*k+capacity n (2^n-k) b := by
  by_cases half : 2^n ≤ 2*k
  · have law := complementary_capacity (b:=b) hk half
    omega
  · have law := complementary_capacity (b:=b) (k:=2^n-k) (Nat.sub_le ..) (by omega)
    rw [show 2^n-(2^n-k)=k by omega] at law
    omega

theorem mirrored_steps {n k b : ℕ} (hk : k < 2^n) :
    capacity n (k+1) b-capacity n k b +
      (capacity n (2^n-k) b-capacity n (2^n-(k+1)) b) = 2 := by
  have a := reflection_identity (b:=b) hk.le
  have d := reflection_identity (k:=k+1) (b:=b) hk
  have up := monotone_size (b:=b) (k:=k) (l:=k+1) (Nat.le_succ k) hk
  have down := monotone_size (n:=n) (b:=b) (k:=2^n-(k+1)) (l:=2^n-k) (by omega) (Nat.sub_le ..)
  change capacity n k b ≤ capacity n (k+1) b at up
  omega

theorem jump_reflection {n k b : ℕ} (hk : k < 2^n) (hb : b < n) :
    capacity n (k+1) b = capacity n k b ↔
      capacity n (2^n-k) b = capacity n (2^n-(k+1)) b+2 := by
  have sum_ := mirrored_steps (b:=b) hk
  have steps := step_zero_or_two hk hb
  omega

end Green51AffineMultiplicity

#print axioms Green51AffineMultiplicity.reflection_identity
#print axioms Green51AffineMultiplicity.mirrored_steps
#print axioms Green51AffineMultiplicity.jump_reflection
