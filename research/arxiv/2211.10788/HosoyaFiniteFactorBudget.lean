import HosoyaBudgetedRadical
import HosoyaScaledRootCertificate

/-! One finite root group and a residue search for each affordable divisor
of the reduced constant term decide the factor-budget test. -/
namespace Arxiv.«2211.10788».FactorBudget
open Polynomial Finset Filter Erdos478 Erdos478.FrobeniusCounts Erdos478.CollisionLaw
open Erdos478.RootMoments RootObstruction PrimeFibre
open scoped Classical Topology ArithmeticFunction.Omega
noncomputable section

private theorem covers_of_cofinal {g : ℤ[X]} (hm : g.Monic) (hd : 0<g.natDegree)
    (sep : (g.map (Int.castRingHom ℚ)).Separable) {k : ℕ} (roots : cofinalRoots g k) :
    coversRoots g := by
  let K := SplittingDensity.SplitField g
  let : Normal ℚ K := SplittingField.instNormal (g.map (Int.castRingHom ℚ))
  let w (v : Unit → ℕ) : ℝ := if v ()=0 then 1 else 0
  have avg := observable_mean mertensAverage (fun _ : Unit => g) K
    (fun _ => ⟨⟨hm,hd,sep⟩,single_normal_split g⟩) w
  have zero : Tendsto (fun X => mertensAverage.avg X (absence g)) atTop (𝓝 0) := by
    apply mean_of_change mertensAverage (b:=0) 0
    · intro p _ pr
      obtain ⟨n,_,_,hit⟩ := roots p pr.pos 0
      have has : primeRoots g p≠0 := by
        intro none
        apply (primeRoots_zero pr g).mp none ((n:ℤ):ZMod p)
        rw [eval₂_at_intCast]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hit
      simp [absence,has]
    · simp
  have mass : uniform (Aut K) (fun σ => if fixed K g σ=0 then (1:ℝ) else 0)=0 :=
    tendsto_nhds_unique avg zero
  have sum := (div_eq_zero_iff.mp mass).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  change ∀ σ : Aut K, 0 < fixed K g σ
  intro σ
  apply Nat.pos_of_ne_zero
  intro bad
  have one := (sum_eq_zero_iff_of_nonneg (s:=univ)
    (f:=fun τ : Aut K => if fixed K g τ=0 then (1:ℝ) else 0) (by intros;positivity)).mp sum σ (mem_univ _)
  simp [bad] at one

def finiteBudget (g : ℤ[X]) (k : ℕ) : Prop :=
  0<g.natDegree ∧ coversRoots g ∧ ∃ d∈(g.eval 0).natAbs.divisors, Ω d<k ∧
    finiteUnitRoot (scale g d) ((d*badModulus g)^3)

theorem finite_budget_iff {f g : ℤ[X]} (h : UnitReduction f g) (k : ℕ) :
    cofinalRoots f k ↔ finiteBudget g k := by
  rw [cofinal_radical h k]
  constructor
  · intro roots
    have hd : 0<g.natDegree := by
      by_contra! z
      obtain ⟨x,_,_,hit⟩ := roots 2 (by decide) 0
      rw [h.monic.natDegree_eq_zero.mp (by omega),eval_one] at hit
      exact (by decide : ¬(2:ℤ)∣1) hit
    obtain ⟨d,div,cost,all⟩ := (finite_divisor_budget h.constant_ne k).mp roots
    have mp := pow_pos (Nat.mul_pos (Nat.pos_of_mem_divisors div) (badModulus_pos h.separable h.constant_ne)) 3
    exact ⟨hd,covers_of_cofinal h.monic hd h.separable roots,d,div,cost,(finite_unit_root_iff _ mp).mpr (all _ mp)⟩
  · rintro ⟨hd,cover,d,div,cost,hit⟩
    have dp := Nat.pos_of_mem_divisors div
    exact roots_of_scaling dp cost (scaled_roots_of_certificate h.monic hd h.separable h.constant_ne cover dp hit)

#print axioms finite_budget_iff
end
end Arxiv.«2211.10788».FactorBudget
