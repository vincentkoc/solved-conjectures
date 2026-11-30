import CunninghamJonesPrimeDegreePopulation

/-! One set of density-one odd parameters works in every affordable degree. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Classical Topology
noncomputable section

def layerCost (j : ℕ) := max j.sqrt (localFactors j).card

def stableLayerWindow (t : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → orderHeight (layerCost j)≤t →
    Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ))

theorem layer_parameter_weight {T : ℕ} (big : orderHeight 0≤T) :
    (lastOrderCost T+2)^3*((oddParameters T).filter (fun t => ¬stableLayerWindow t)).card≤1344*T := by
  let k := lastOrderCost T
  let S := (range ((k+1)^2+1)).filter (fun j => 0 < j ∧ layerCost j≤k)
  let B := (oddParameters T).filter (fun t => ¬stableLayerWindow t)
  have sub : B⊆S.biUnion (fun j => exceptional j T) := by
    intro t ht
    obtain ⟨mem,bad⟩ := mem_filter.mp ht
    obtain ⟨lt,three,odd⟩ := mem_filter.mp mem
    have l := Nat.le_of_lt_succ (mem_range.mp lt)
    simp only [stableLayerWindow,not_forall] at bad
    obtain ⟨j,jp,admitJ,red⟩ := bad
    have le : layerCost j≤k := cost_le_last (admitJ.trans l)
    have sz := (le_max_left j.sqrt (localFactors j).card).trans le
    have jle := (Nat.lt_succ_sqrt' j).le.trans (Nat.pow_le_pow_left (Nat.succ_le_succ sz) 2)
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le jle),jp,le⟩,
      mem_filter.mpr ⟨lt,three,odd,red⟩⟩
  let C := 96*(Nat.log 2 T+1)*(k+2)^6*2^k
  have rows (j : ℕ) (h : j∈S) : (exceptional j T).card≤C := by
    obtain ⟨r,jp,le⟩ := mem_filter.mp h
    have f : (localFactors j).card≤k := (le_max_right _ _).trans le
    exact bounded_layer_count jp (Nat.le_of_lt_succ (mem_range.mp r)) (by omega) T
  have pack := ((card_le_card sub).trans (card_biUnion_le (s:=S) (t:=fun j => exceptional j T))).trans
    (sum_le_sum rows)
  have sc : S.card≤(k+2)^2 := by
    have u := card_filter_le (range ((k+1)^2+1)) (fun j => 0 < j ∧ layerCost j≤k)
    rw [card_range] at u
    exact u.trans (by rw [show (k+2)^2=(k+1)^2+(2*k+3) by ring];omega)
  rw [sum_const,nsmul_eq_mul] at pack
  have upper := pack.trans (Nat.mul_le_mul_right C sc)
  have l := log_height_bound T
  change Nat.log 2 T+1≤14*(k+2) at l
  have paid := last_cost_paid big
  change (k+2)^12*2^k≤T at paid
  change (k+2)^3*B.card≤1344*T
  calc _ ≤ (k+2)^3*((k+2)^2*(96*(14*(k+2))*(k+2)^6*2^k)) := by
             apply Nat.mul_le_mul_left
             exact upper.trans (by dsimp [C];gcongr)
       _ = 1344*((k+2)^12*2^k) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ paid

theorem typical_layer_window :
    Tendsto (fun T : ℕ => (((oddParameters T).filter stableLayerWindow).card:ℝ)/(oddParameters T).card)
      atTop (𝓝 1) := parameter_density_of_weight layer_parameter_weight

#print axioms typical_layer_window
end
end CunninghamChain.JonesFactorCounting
