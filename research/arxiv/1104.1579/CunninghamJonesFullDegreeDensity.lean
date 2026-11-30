import CunninghamJonesFullDegreeGrid
import CunninghamJonesTypicalPrimePowers

/-! Almost all odd parameters pass every admissible prime-power degree up to any subcube-root cutoff. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Topology Classical
noncomputable section

theorem grid_covers {H : ℕ→ℕ} (small : ∀ b : ℕ, ∀ᶠ t : ℕ in atTop, b*(H t)^3 ≤ t) (k : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ t≤T, H t ≤ gridDegree (gridIndex T k) := by
  let b := 2^(12*(k+1))
  obtain ⟨start,fee⟩ := eventually_atTop.mp (small b)
  let M := (range start).sup H
  filter_upwards [log_two_tendsto.eventually_ge_atTop (12*(M+k+1))] with T large t ht
  let m := gridIndex T k
  have mm : M ≤ m := by dsimp [m,gridIndex];omega
  by_cases early : t<start
  · exact (le_sup (s:=range start) (f:=H) (mem_range.mpr early)).trans
      (mm.trans ((Nat.lt_two_pow_self (n:=m)).le.trans (Nat.le_self_pow (by decide : 4≠0) _)))
  have paid := (fee t (by omega)).trans ht
  have room : Nat.log 2 T+1≤12*(k+1)+m*4*3 := by dsimp [m,gridIndex];omega
  have upper : T < b*(gridDegree m)^3 := by
    apply (Nat.lt_pow_succ_log_self (by decide : 1<2) T).trans_le
    dsimp [b,gridDegree];rw [←pow_mul,←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    omega
  exact (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
    ((Nat.lt_of_mul_lt_mul_left (paid.trans_lt upper)).le)

def fullStable (H : ℕ→ℕ) (t : ℕ) := ∀ q e : ℕ, fullBase q → 0<e → q^e ≤ H t →
  Irreducible ((jonesSumPolynomial (jonesConstant t) (q^e)).map (Int.castRingHom ℚ))

theorem full_bad_parameters {H : ℕ→ℕ} (small : ∀ b : ℕ, ∀ᶠ t : ℕ in atTop, b*(H t)^3 ≤ t) (k : ℕ) :
    ∀ᶠ T : ℕ in atTop, 2^(12*k)*((oddParameters T).filter (fun t => ¬fullStable H t)).card ≤ 547200*T := by
  filter_upwards [grid_covers small k,grid_height_bound k] with T cover bound
  let J := gridDegree (gridIndex T k)
  have sub : (oddParameters T).filter (fun t => ¬fullStable H t) ⊆ (fullFailures J T).image Prod.snd := by
    intro t h
    obtain ⟨ok,red⟩ := mem_filter.mp h
    obtain ⟨lt,three,odd⟩ := mem_filter.mp ok
    have ht := Nat.le_of_lt_succ (mem_range.mp lt)
    simp only [fullStable,not_forall] at red
    obtain ⟨q,e,base,ep,le,no⟩ := red
    refine mem_image.mpr ⟨(q^e,t),mem_fullFailures.mpr ?_,rfl⟩
    exact ⟨⟨pow_pos base.1.pos _,le.trans (cover t ht)⟩,ht,⟨three,odd,no⟩,q,e,base,ep,rfl⟩
  exact (Nat.mul_le_mul_left _ ((card_le_card sub).trans card_image_le)).trans bound

theorem full_prime_power_density_one (H : ℕ→ℕ)
    (small : Tendsto (fun t : ℕ => (H t:ℝ)^3/t) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ => (((oddParameters T).filter (fullStable H)).card:ℝ)/(oddParameters T).card)
      atTop (𝓝 1) := by
  have costs (b : ℕ) : ∀ᶠ t : ℕ in atTop, b*(H t)^3 ≤ t := by
    have h := (small.const_mul (b:ℝ)).eventually (gt_mem_nhds (by simp : (b:ℝ)*0<1))
    filter_upwards [h,eventually_ge_atTop (1:ℕ)] with t h tp
    rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at h
    exact_mod_cast h.le
  apply complement_density
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  intro eps ep
  obtain ⟨k,hk⟩ := exists_nat_gt ((2188800:ℝ)/eps)
  have pow : k ≤ 2^(12*k) := (Nat.lt_two_pow_self (n:=k)).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  let B : ℕ := 2^(12*k)
  have scale : (2188800:ℝ) < (B:ℝ)*eps := (div_lt_iff₀ ep).mp (hk.trans_le (by exact_mod_cast pow))
  filter_upwards [full_bad_parameters costs k,eventually_ge_atTop (8:ℕ)] with T bound tp
  let D := (oddParameters T).card
  let N := ((oddParameters T).filter (fun t => ¬fullStable H t)).card
  have four : T≤4*D := by dsimp [D];rw [odd_parameter_count];omega
  have den : 0<(D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have pos : 0<(B:ℝ) := by dsimp [B];positivity
  have num : (B:ℝ)*(N:ℝ) ≤ 2188800*(D:ℝ) := by
    exact_mod_cast (show B*N≤2188800*D by change B*N≤547200*T at bound;omega)
  apply (div_lt_iff₀ den).mpr
  apply (lt_of_mul_lt_mul_left (a:=(B:ℝ)) _ pos.le)
  nlinarith only [num,mul_lt_mul_of_pos_right scale den]

#print axioms grid_covers
#print axioms full_bad_parameters
#print axioms full_prime_power_density_one
end
end CunninghamChain.JonesFactorCounting
