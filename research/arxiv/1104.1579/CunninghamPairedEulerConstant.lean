import CunninghamClippedSieve
import CunninghamFullWidthProductBound
import CunninghamDistinctPairedResidues

/-! Beyond the colliding residues the normalized Euler products decrease
to a positive limit. The fixed finite cutoff retains all exceptional primes. -/
namespace CunninghamChain.PairedFixedDivisor
open Filter Finset Real PrimeModulusSieve
open scoped Topology Classical
noncomputable section

def cleanCut (n : ℕ) := max (2^(n+1)) (8*(2*n)^2+2*(2*n)+n+3)

theorem cleanCut_bounds (n : ℕ) :
    2^(n+1) ≤ cleanCut n ∧ 8*(2*n)^2 ≤ cleanCut n ∧ 2*(2*n) ≤ cleanCut n ∧ n+2 ≤ cleanCut n := by
  have a : 2^(n+1) ≤ cleanCut n := le_max_left ..
  have b : 8*(2*n)^2+2*(2*n)+n+3 ≤ cleanCut n := le_max_right ..
  omega

theorem density_split {H y z : ℕ} (hy : H≤y) (yz : y≤z) (B : (q : ℕ) → Finset (ZMod q)) :
    partialDensity H z B = partialDensity H y B * partialDensity y z B := by
  let P := H.primesLE
  let Q := y.primesLE
  let R := z.primesLE
  have pq : P ⊆ Q := Nat.primesLE_mono hy
  have qr : Q ⊆ R := Nat.primesLE_mono yz
  have eq : R \ P = (Q \ P) ∪ (R \ Q) := by
    ext q
    simp only [mem_union]
    grind
  have dis : Disjoint (Q \ P) (R \ Q) := disjoint_left.mpr (fun q u v => (mem_sdiff.mp v).2 (mem_sdiff.mp u).1)
  unfold partialDensity
  change (∏ q∈R \ P,_) = _
  rw [eq,prod_union dis]

def tailMass (n z : ℕ) : ℝ :=
  partialDensity (cleanCut n) (max (cleanCut n) z) (blocked n) *
    (mertensProduct (max (cleanCut n) z))^(2*n)

theorem tailMass_lower (n z : ℕ) : (1:ℝ)/2 ≤ tailMass n z := by
  let H := cleanCut n
  let Z := max H z
  let T := Z.primesLE \ H.primesLE
  have above (q) (h : q∈T) : H<q :=
    lt_of_not_ge (fun le => (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨le,Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1⟩))
  have bd := cleanCut_bounds n
  exact normalized_product H (2*n) Z (by dsimp [H];omega) bd.2.1 T sdiff_subset above (fun q => (blocked n q).card)
    (fun q h => blocked_card n q (Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1))

theorem tailMass_antitone (n : ℕ) : Antitone (tailMass n) := by
  intro y z yz
  let H := cleanCut n
  let Y := max H y
  let Z := max H z
  have hy : H≤Y := le_max_left ..
  have top : Y≤Z := max_le_max_left H yz
  have bd := cleanCut_bounds n
  have prod := equal_width_product top (bd.2.2.1.trans hy) (fun q => (blocked n q).card) (by
    intro q h
    have qp := Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
    have lo : Y<q := lt_of_not_ge (fun le => (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨le,qp⟩))
    exact blocked_card_exact n q qp (by dsimp [H] at hy;omega) (bd.1.trans_lt (hy.trans_lt lo)))
  change partialDensity Y Z (blocked n) ≤ (mertensProduct Y/mertensProduct Z)^(2*n) at prod
  rw [div_pow] at prod
  have bound := (le_div_iff₀ (pow_pos (mertens_pos Z) _)).mp prod
  have nn : 0 ≤ partialDensity H Y (blocked n) := by
    have pos := (by norm_num : (0:ℝ)<1/2).trans_le (tailMass_lower n y)
    change 0 < partialDensity H Y (blocked n)*(mertensProduct Y)^(2*n) at pos
    exact (pos_of_mul_pos_left pos (pow_pos (mertens_pos Y) _).le).le
  change partialDensity H Z (blocked n)*(mertensProduct Z)^(2*n) ≤ _
  rw [density_split hy top,mul_assoc]
  exact mul_le_mul_of_nonneg_left bound nn

def pairedEulerLimit (n : ℕ) : ℝ := ⨅ z,tailMass n z

theorem pairedEulerLimit_pos (n : ℕ) : 0<pairedEulerLimit n :=
  (by norm_num : (0:ℝ)<1/2).trans_le (le_ciInf (tailMass_lower n))

theorem pairedEulerLimit_spec (n : ℕ) : Tendsto (tailMass n) atTop (𝓝 (pairedEulerLimit n)) :=
  tendsto_atTop_ciInf (tailMass_antitone n) ⟨1/2,fun _ ⟨z,eq⟩ => eq ▸ tailMass_lower n z⟩

#print axioms pairedEulerLimit_pos
#print axioms pairedEulerLimit_spec
end
end CunninghamChain.PairedFixedDivisor
