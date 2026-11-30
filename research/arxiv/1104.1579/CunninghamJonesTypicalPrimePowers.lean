import CunninghamJonesMovingPrimePowers
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Relative density among odd Jones parameters, with the moving polynomial-degree test. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Topology Classical
noncomputable section

def oddParameters (T : ℕ) := (range (T+1)).filter (fun t => 3≤t ∧ Odd t)

theorem odd_parameter_count (T : ℕ) : (oddParameters T).card=(T-1)/2 := by
  let f := fun k : ℕ => 2*k+3
  have eq : oddParameters T=(range ((T-1)/2)).image f := by
    ext t
    simp only [oddParameters,mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨ht,three,k,hk⟩
      exact ⟨k-1,by omega,by dsimp [f];omega⟩
    · rintro ⟨k,hk,rfl⟩
      dsimp [f]
      exact ⟨by omega,by omega,k+1,by omega⟩
  rw [eq,card_image_of_injective _ (show Function.Injective f from fun a b h => by dsimp [f] at h;omega),card_range]

theorem negligible_parameters (A : ℕ→Finset (ℕ×ℕ))
    (sub : ∀ᶠ T : ℕ in atTop,(A T).card^2≤T) :
    Tendsto (fun T : ℕ => (((A T).image Prod.snd).card:ℝ)/(oddParameters T).card)
      atTop (𝓝 0) := by
  have h := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_div_atTop (4:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun T => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [sub,eventually_ge_atTop (8:ℕ)] with T count big
    have nat : T≤4*(oddParameters T).card := by rw [odd_parameter_count];omega
    have op : 0<((oddParameters T).card:ℝ) := by exact_mod_cast (show 0<(oddParameters T).card by omega)
    have tp : 0<(T:ℝ) := by positivity
    have mul : (T:ℝ)≤4*(oddParameters T).card := by exact_mod_cast nat
    have countR : (((A T).card:ℝ))^2≤(T:ℝ) := by exact_mod_cast count
    have non := Real.sqrt_nonneg (T:ℝ)
    have bound := (sq_le_sq₀ (Nat.cast_nonneg _) non).mp (countR.trans_eq (Real.sq_sqrt tp.le).symm)
    have small : (((A T).image Prod.snd).card:ℝ)≤Real.sqrt T :=
      (show (((A T).image Prod.snd).card:ℝ)≤(A T).card by exact_mod_cast card_image_le).trans bound
    apply (div_le_div_iff₀ op (Real.sqrt_pos.mpr tp)).mpr
    exact (mul_le_mul_of_nonneg_right small non).trans (by simpa [←sq,Real.sq_sqrt tp.le] using mul)

def stable (q t : ℕ) : Prop := ∀ e : ℕ, (q^e)^(8*towerCost q)≤t →
  Irreducible ((jonesSumPolynomial (jonesConstant t) (q^e)).map (Int.castRingHom ℚ))

theorem power_failures_parameters {q : ℕ} (prime : q.Prime) (T : ℕ) :
    (powerFailures q 2 T).image Prod.snd=(oddParameters T).filter (fun t => ¬stable q t) := by
  ext t
  simp only [mem_image,Prod.exists,mem_filter,oddParameters,mem_range]
  constructor
  · rintro ⟨j,t',mem,rfl⟩
    obtain ⟨inside,⟨e,je⟩,size⟩ := mem_filter.mp mem
    obtain ⟨_,le,three,odd,no⟩ := mem_failures.mp inside
    refine ⟨⟨by omega,three,odd⟩,fun good => no ?_⟩
    change q^e=j at je
    subst j
    exact good e (by simpa using size)
  · rintro ⟨⟨lt,three,odd⟩,h⟩
    simp only [stable,not_forall] at h
    obtain ⟨e,w⟩ := h
    obtain ⟨size,no⟩ := w
    let j := q^e
    have jp : 0<j := pow_pos prime.pos _
    have cp : 0<8*towerCost q := by unfold towerCost;positivity
    have jl := (Nat.le_self_pow cp.ne' j).trans size
    refine ⟨j,t,mem_filter.mpr ⟨mem_failures.mpr ⟨⟨jp,by omega⟩,by omega,three,odd,no⟩,⟨e,rfl⟩,?_⟩,rfl⟩
    simpa [j] using size

theorem complement_density (P : ℕ→Prop)
    (h : Tendsto (fun T : ℕ => (((oddParameters T).filter (fun t => ¬P t)).card:ℝ)/(oddParameters T).card)
      atTop (𝓝 0)) :
    Tendsto (fun T : ℕ => (((oddParameters T).filter P).card:ℝ)/(oddParameters T).card) atTop (𝓝 1) := by
  have H := (tendsto_const_nhds (x:=(1:ℝ))).sub h
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with T big
  have nonzero : ((oddParameters T).card:ℝ)≠0 := by
    exact_mod_cast (show (oddParameters T).card≠0 by rw [odd_parameter_count];omega)
  have eq := Finset.card_filter_add_card_filter_not (s:=oddParameters T) (p:=P)
  have re : (((oddParameters T).filter (P)).card:ℝ)+
      ((oddParameters T).filter (fun t => ¬P t)).card=(oddParameters T).card := by exact_mod_cast eq
  change 1-_/((oddParameters T).card:ℝ)=_/_
  field_simp
  linarith only [re]

theorem prime_power_density_one {q : ℕ} (prime : q.Prime) (odd : Odd q) :
    Tendsto (fun T : ℕ => (((oddParameters T).filter (stable q)).card:ℝ)/(oddParameters T).card)
      atTop (𝓝 1) := by
  apply complement_density
  simpa only [power_failures_parameters prime] using
    negligible_parameters (powerFailures q 2) (power_degree_subpower prime odd (by decide))

def stableSmooth (D t : ℕ) : Prop := ∀ E j, fits D 2 t E → j∣D^E →
  Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ))

theorem smooth_failures_parameters {D : ℕ} (big : 1<D) (T : ℕ) :
    (movingTower D 2 T).image Prod.snd=(oddParameters T).filter (fun t => ¬stableSmooth D t) := by
  ext t
  simp only [mem_image,Prod.exists,mem_filter,oddParameters,mem_range]
  constructor
  · rintro ⟨j,t',mem,rfl⟩
    obtain ⟨le,⟨three,odd,no⟩,E,ok,div⟩ := (mem_movingTower big (by decide)).mp mem
    exact ⟨⟨by omega,three,odd⟩,fun stable => no (stable E j ok div)⟩
  · rintro ⟨⟨lt,three,odd⟩,h⟩
    simp only [stableSmooth,not_forall] at h
    obtain ⟨E,j,ok,div,no⟩ := h
    exact ⟨j,t,(mem_movingTower big (by decide)).mpr ⟨by omega,⟨three,odd,no⟩,E,ok,div⟩,rfl⟩

theorem smooth_degree_density_one {D : ℕ} (big : 1<D) (odd : Odd D) :
    Tendsto (fun T : ℕ => (((oddParameters T).filter (stableSmooth D)).card:ℝ)/(oddParameters T).card)
      atTop (𝓝 1) := by
  apply complement_density
  simpa only [smooth_failures_parameters big] using
    negligible_parameters (movingTower D 2) (moving_tower_subpower big odd (by decide))

#print axioms negligible_parameters
#print axioms power_failures_parameters
#print axioms prime_power_density_one
#print axioms smooth_degree_density_one
end
end CunninghamChain.JonesFactorCounting
