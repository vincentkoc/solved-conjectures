import Green39DifferencePath
import Green39BinomialAvoidance
import Green39ReflectedCentres

/-! # Expected uncovered fraction from one reflected copy of a random sample -/

open Finset Real Green39DifferencePath Green39BinomialAvoidance Green39ReflectedCentres
open Green39SampledHoleMeans Green39IndependentSliceProbability Green39SliceExtensions
open Green39CyclicAffineCatalogue Green39CatalogueTails Filter Topology
open scoped Classical Pointwise

namespace Green39ReflectedMean

noncomputable local instance (priority := 2000) (p : ℕ) : DecidableEq (ZMod p) :=
  fun a b => Classical.propDecidable (a=b)

abbrev reflect (p : ℕ) : Fin 1 → ZMod p ≃ ZMod p :=
  transforms (shapes (fun _ => (0 : ZMod p)))

theorem miss_upper {p k : ℕ} [Fact p.Prime] (pos : 0<k) (fit : k≤p) (x : ZMod p) :
    chance (fun A : Finset (ZMod p) => x∉A-A) k ≤ exp (-((k:ℝ)-1)*k/p) := by
  classical
  by_cases z : x=0
  · subst x
    have empty : good (fun A : Finset (ZMod p) => (0 : ZMod p)∉A-A) k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨size,miss⟩ := mem_good.mp hA
      obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
      exact miss (mem_sub.mpr ⟨a,ha,a,ha,sub_self _⟩)
    unfold chance
    rw [empty,card_empty,Nat.cast_zero,zero_div]
    exact (exp_pos _).le
  have le : p+1-k ≤ p := by omega
  have formula : ((p+1-k:ℕ):ℝ) = (p:ℝ)+1-k := by rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  have order : 0<p := (Fact.out : p.Prime).pos
  apply le_trans _ (show ((p+1-k).choose k:ℝ)/(p.choose k:ℝ) ≤ _ by
    have estimate := avoid_exp order fit le
    rw [formula] at estimate
    convert estimate using 2
    ring)
  unfold chance
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast compressed_count x z k

theorem mean_upper {p k : ℕ} [Fact p.Prime] (pos : 0<k) (fit : k≤p) :
    meanHoles (reflect p) k ≤ (p:ℝ)*exp (-((k:ℝ)-1)*k/p) := by
  rw [mean_as_sum]
  calc
    _ ≤ ∑ _x : ZMod p, exp (-((k:ℝ)-1)*k/p) := by
      apply sum_le_sum
      intro x _
      simpa only [reflect,difference_only] using miss_upper pos fit x
    _ = _ := by simp

theorem square_upper {p k : ℕ} [Fact p.Prime] (pos : 1≤k) (eq : p.sqrt=k) :
    meanHoles (reflect p) k/(p:ℝ) ≤ exp (-1+3/((k:ℝ)+1)) := by
  have pp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  have kp : (1:ℝ)≤k := by exact_mod_cast pos
  have big : (p:ℝ) ≤ ((k:ℝ)+1)^2 := by
    exact_mod_cast (show p≤(k+1)^2 by simpa [←eq] using (Nat.lt_succ_sqrt' p).le)
  have ge := div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr kp) (by positivity : 0≤(k:ℝ))) pp big
  have fit := eq ▸ Nat.sqrt_le_self p
  have mean := (div_le_iff₀ pp).mpr (by simpa only [mul_comm (p:ℝ) (exp _)] using mean_upper (p:=p) pos fit)
  apply mean.trans
  apply exp_le_exp.mpr
  calc
    -((k:ℝ)-1)*k/p ≤ -((k-1)*k/(k+1)^2) := by simpa only [neg_mul,neg_div] using neg_le_neg ge
    _ ≤ -1+3/(k+1) := by
      have nz : 0 < (k:ℝ)+1 := by positivity
      field_simp
      nlinarith

#print axioms miss_upper
#print axioms mean_upper
#print axioms square_upper

end Green39ReflectedMean
