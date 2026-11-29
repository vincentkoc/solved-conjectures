import Green33PowerTransferLimits
import Mathlib.Analysis.Real.Sqrt

/-! # Fixed-multiplicity sum and difference basis limits

Schmutz--Tait prove the two difference limits for odd prime fields.
Li--Yip prove them under a weak admissibility condition and ask about an
additive analogue. Here both parity limits exist for arbitrary nontrivial
finite abelian groups. For a group of the form `G × G`, the whole sequence
converges. The two parity constants for a general group can be different
as far as the theorem asserts. -/

namespace Green33SignedPowerLimits

open Filter Topology Finset Green33PowerSlopes Green33PowerPatch Green33PowerSeedTransfer
  Green33PowerBasisMinimum Green33PowerTransferLimits

variable {H G : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]
  [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- Li--Yip normalization, using the square root of the multiplicity times
the ambient group order. -/
noncomputable def normalized (H : Type*) [AddCommGroup H] [DecidableEq H] [Fintype H]
    (d : Bool) (g : ℕ) : ℝ :=
  minimum H d g / Real.sqrt ((g:ℝ) * Fintype.card H)

lemma normalized_equiv (e : H ≃+ G) (d : Bool) (g : ℕ) :
    normalized H d g = normalized G d g := by
  rw [normalized,normalized,minimum_equiv e,Fintype.card_congr e.toEquiv]

/-- The same limit result holds over any fixed finite abelian direct factor. -/
theorem fixed_factor_limit (H G : Type*) [AddCommGroup H] [DecidableEq H] [Fintype H]
    [AddCommGroup G] [DecidableEq G] [Fintype G] (hG : 1 < Fintype.card G) (d : Bool) (g : ℕ) :
    ∃ c : ℝ, Tendsto (fun n => normalized (Tower H G n) d g) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := tower_limit H G hG d g
  let D := Real.sqrt ((g:ℝ)*Fintype.card H)
  refine ⟨c/D,(hc.div_const D).congr ?_⟩
  intro n
  have hs : Real.sqrt ((g:ℝ)*Fintype.card (Tower H G n)) = D * (Fintype.card G:ℝ)^n := by
    simp only [Tower,Power,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,
      Nat.cast_pow]
    rw [← mul_assoc,Real.sqrt_mul (by positivity),Real.sqrt_mul_self (by positivity)]
  rw [normalized,hs,div_div,mul_comm D]

/-- Group the coordinates into the fixed prefix and the two varying blocks. -/
def flatten (G : Type*) [AddCommGroup G] (r n : ℕ) :
    Tower (Power G r) G n ≃+ Power G (2*n+r) :=
  ((AddEquiv.refl _).prodCongr (splitPower G n n).symm).trans
    ((splitPower G r (n+n)).symm.trans
      (AddEquiv.arrowCongr (finCongr (by omega)) (AddEquiv.refl G)))

/-- For every fixed prefix length, including both parities, the normalized
minimum has a finite limit. Set `d=false` for sums and `d=true` for differences. -/
theorem parity_limit (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G]
    (hG : 1 < Fintype.card G) (d : Bool) (g r : ℕ) :
    ∃ c : ℝ, Tendsto (fun n => normalized (Power G (2*n+r)) d g) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := fixed_factor_limit (Power G r) G hG d g
  exact ⟨c,hc.congr (fun n => normalized_equiv (flatten G r n) d g)⟩

/-- A square base group gives a genuine limit over every dimension. -/
theorem square_group_limit (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G]
    (hG : 1 < Fintype.card G) (d : Bool) (g : ℕ) :
    ∃ c : ℝ, Tendsto (fun n => normalized (Power (G × G) n) d g) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := parity_limit G hG d g 0
  refine ⟨c,hc.congr fun n => normalized_equiv ?_ d g⟩
  let e : Power (G × G) n ≃+ (Power G n × Power G n) :=
    { toEquiv := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => G) (fun _ => G)
      map_add' := fun _ _ => rfl }
  exact ((AddEquiv.arrowCongr (finCongr (by omega : 2*n+0=n+n)) (AddEquiv.refl G)).trans
    (splitPower G n n)).trans e.symm

#print axioms Green33SignedPowerLimits.normalized
#print axioms Green33SignedPowerLimits.normalized_equiv
#print axioms Green33SignedPowerLimits.fixed_factor_limit
#print axioms Green33SignedPowerLimits.flatten
#print axioms Green33SignedPowerLimits.parity_limit
#print axioms Green33SignedPowerLimits.square_group_limit

end Green33SignedPowerLimits
