import Green39CountingAffineCovers
import Green39TypicalDifferenceSet

/-! # Full coverage by logarithmically many shifts of the reflected sample -/

open Filter Topology Real Finset Green39CountingAffineCovers Green39ReflectedCentres
open Green39ReflectedMean Green39TypicalDifferenceSet Green39IndependentSliceProbability
open Green39CyclicAffineCatalogue Green39CatalogueTails
open scoped Classical Pointwise

namespace Green39LogReflections

noncomputable local instance (priority := 2000) (p : ℕ) : DecidableEq (ZMod p) :=
  fun a b => Classical.propDecidable (a=b)

def reflectedFull (p c : ℕ) [NeZero p] (A : Finset (ZMod p)) : Prop :=
  ∃ v : Fin c → ZMod p, holes (transforms (shapes v)) A = 0

theorem reflect_budget {p : ℕ} [Fact p.Prime] {b : ℝ} (bp : 1<b)
    (A : Finset (ZMod p)) (small : holes (reflect p) A < exp (-1/b)*p) :
    reflectedFull p ⌈b*log p⌉₊ A := by
  let c := ⌈b*log (p:ℝ)⌉₊
  have pp : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have pp' := zero_lt_one.trans pp
  have bb := zero_lt_one.trans bp
  have fit : b*log p ≤ c := Nat.le_ceil _
  have cp : 0<c := Nat.ceil_pos.mpr (mul_pos bb (log_pos pp))
  have ratio : ((((A-A)ᶜ.card:ℕ):ℝ)/(p:ℝ)) < exp (-1/b) := by
    apply (div_lt_iff₀ pp').mpr
    simpa only [holes,reflect,difference_only] using small
  obtain ⟨v,hv⟩ := centred_power A c
  refine ⟨v,?_⟩
  have lim : exp (-1/b)^c ≤ 1/(p:ℝ) := by
    rw [←exp_nat_mul,←exp_log pp',one_div,←exp_neg]
    apply exp_le_exp.mpr
    have mult := (le_div_iff₀ bb).mpr (show log p*b ≤ c by simpa [mul_comm] using fit)
    calc
      (c:ℝ)*(-1/b) = -((c:ℝ)/b) := by ring
      _ ≤ -log (p:ℝ) := neg_le_neg mult
  have few : holes (transforms (shapes v)) A < 1 := calc
    _ ≤ _ := hv
    _ < (p:ℝ)*exp (-1/b)^c := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ ratio (by positivity) cp.ne') pp'
    _ ≤ (p:ℝ)*(1/(p:ℝ)) := mul_le_mul_of_nonneg_left lim pp'.le
    _ = _ := by field_simp
  unfold holes at few ⊢
  norm_cast at few ⊢
  omega

theorem reflected_probability {b η : ℝ} (bp : 1<b) (hp : 0<η) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [Fact p.Prime], p.sqrt=k →
      chance (fun A => ¬reflectedFull p ⌈b*log p⌉₊ A) k < η := by
  have bb := zero_lt_one.trans bp
  have gain : exp (-1)<exp (-1/b) := exp_lt_exp.mpr ((lt_div_iff₀ bb).mpr (by linarith))
  let δ := exp (-1/b)-exp (-1)
  have dp : 0<δ := sub_pos.mpr gain
  filter_upwards [upper_tail dp hp] with k bound
  intro p _ eq
  apply lt_of_le_of_lt _ (bound p eq)
  apply chance_mono
  intro A miss
  contrapose! miss
  apply reflect_budget bp
  simpa only [δ,add_sub_cancel] using miss

#print axioms reflect_budget
#print axioms reflected_probability

end Green39LogReflections
