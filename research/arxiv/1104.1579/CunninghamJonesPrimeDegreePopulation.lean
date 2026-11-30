import CunninghamJonesOrderHeight
import CunninghamJonesTypicalPrimePacking
import CunninghamJonesFullDensityDegrees
import CunninghamJonesTypicalPrimePowers

/-! A relative-density-one set on each axis for Jones's prime-degree specializations. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Topology Classical
noncomputable section

def stablePrimeDegrees (L : ℕ→ℕ) (t : ℕ) : Prop :=
  ∀ q : ℕ, sufficientOrder L q → orderHeight (orderCost L q)≤t →
    Irreducible ((jonesSumPolynomial (jonesConstant t) q).map (Int.castRingHom ℚ))

theorem failure_parameter_cover (L : ℕ→ℕ) (T : ℕ) :
    (oddParameters T).filter (fun t => ¬stablePrimeDegrees L t) ⊆
    (primeCostFailures L (lastOrderCost T) T).image Prod.snd := by
  intro t ht
  obtain ⟨mem,bad⟩ := mem_filter.mp ht
  obtain ⟨lt,three,odd⟩ := mem_filter.mp mem
  have le : t≤T := Nat.le_of_lt_succ (mem_range.mp lt)
  simp only [stablePrimeDegrees,not_forall] at bad
  obtain ⟨q,ok,admitQ,red⟩ := bad
  have qmem := mem_affordableDegrees.mpr ⟨ok,cost_le_last (admitQ.trans le)⟩
  apply mem_image.mpr
  refine ⟨(q,t),mem_biUnion.mpr ⟨q,qmem,mem_image.mpr ⟨t,?_,rfl⟩⟩,rfl⟩
  exact mem_filter.mpr ⟨lt,three,odd,red⟩

theorem prime_parameter_weight (L : ℕ→ℕ) {T : ℕ} (big : orderHeight 0≤T) :
    (lastOrderCost T+2)^3*((oddParameters T).filter (fun t => ¬stablePrimeDegrees L t)).card≤1344*T := by
  let k := lastOrderCost T
  let B := ((oddParameters T).filter (fun t => ¬stablePrimeDegrees L t)).card
  have p := ((card_le_card (failure_parameter_cover L T)).trans card_image_le).trans
    (prime_cost_packing L k T)
  have logcap := log_height_bound T
  change Nat.log 2 T+1≤14*(k+2) at logcap
  change B≤96*(Nat.log 2 T+1)*(k+2)^8*2^k at p
  have paid := last_cost_paid big
  change (k+2)^12*2^k≤T at paid
  calc (k+2)^3*B ≤ (k+2)^3*(96*(14*(k+2))*(k+2)^8*2^k) :=
         Nat.mul_le_mul_left _ (p.trans (by gcongr))
       _ = 1344*((k+2)^12*2^k) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ paid

theorem parameter_density_of_weight {P : ℕ→Prop}
    (bound : ∀ {T : ℕ}, orderHeight 0≤T →
      (lastOrderCost T+2)^3*((oddParameters T).filter (fun t => ¬P t)).card≤1344*T) :
    Tendsto (fun T : ℕ => (((oddParameters T).filter P).card:ℝ)/(oddParameters T).card)
      atTop (𝓝 1) := by
  apply complement_density
  have grow : Tendsto (fun T : ℕ => ((lastOrderCost T+2:ℕ):ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun T => Nat.le_add_right _ 2) last_cost_grows
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (grow.const_div_atTop (5376:ℝ))
  · exact Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [eventually_ge_atTop (orderHeight 0),eventually_ge_atTop (8:ℕ)] with T big tp
  let B := ((oddParameters T).filter (fun t => ¬P t)).card
  let D := (oddParameters T).card
  let K := lastOrderCost T+2
  have d : T≤4*D := by dsimp [D];rw [odd_parameter_count];omega
  have den : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have kp : 0<K := by dsimp [K];omega
  have budget : K*B≤5376*D := by
    have w := bound big
    change K^3*B≤1344*T at w
    have h := (Nat.mul_le_mul_right B (Nat.le_self_pow (by decide : 3≠0) K)).trans w
    omega
  change (B:ℝ)/D≤5376/K
  apply (div_le_div_iff₀ den (by exact_mod_cast kp : (0:ℝ)<K)).mpr
  exact_mod_cast (show B*K≤5376*D by simpa [Nat.mul_comm B K] using budget)


theorem typical_prime_degree_parameters (L : ℕ→ℕ) :
    Tendsto (fun T : ℕ => (((oddParameters T).filter (stablePrimeDegrees L)).card:ℝ)/(oddParameters T).card)
      atTop (𝓝 1) := by

  exact parameter_density_of_weight (prime_parameter_weight L)

theorem prime_degree_populations {L : ℕ→ℕ} (grow : Tendsto L atTop atTop) :
    Tendsto (fun X : ℕ => (((range (X+1)).filter (sufficientOrder L)).card:ℝ)/X.primeCounting)
      atTop (𝓝 1) ∧
    Tendsto (fun T : ℕ => (((oddParameters T).filter (stablePrimeDegrees L)).card:ℝ)/(oddParameters T).card)
      atTop (𝓝 1) :=
  ⟨sufficient_order_density grow,typical_prime_degree_parameters L⟩

#print axioms prime_parameter_weight
#print axioms prime_degree_populations
end
end CunninghamChain.JonesFactorCounting
