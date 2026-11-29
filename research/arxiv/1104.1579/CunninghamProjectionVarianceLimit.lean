import CunninghamSiteModelVariance

/-! The variance of each fixed linear projection grows like the squared
Euclidean norm of its coefficient vector times log log x. -/
namespace CunninghamChain.OrbitMoments
open Finset Filter Topology Real PrivateFactors
open scoped Classical
noncomputable section

def variance {ι : Type*} [Fintype ι] (a : ι→ℝ) (H h x : ℕ) :=
  mass (Window H h x)*(∑ j,(a j)^2)-
    (∑ q∈Window H h x,(invPhi q)^2)*(∑ j,a j)^2

theorem variance_sum {ι : Type*} [Fintype ι] (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ)
    (H h x : ℕ) (hi : ∀ j,i j∈Icc 1 H) (apart : Function.Injective (fun j => (b j,i j))) :
    (∑ q : Window H h x,∑ z,invPhi q*(orbitIncrement a b i q z)^2)=variance a H h x := by
  simp_rw [fun q => (orbit_increment_moments a b i hi apart q).2,mul_pow]
  rw [sum_sub_distrib,←sum_mul,←sum_mul]
  rw [sum_coe_sort (Window H h x) (fun q => invPhi q),sum_coe_sort (Window H h x) (fun q => (invPhi q)^2)]
  rfl

theorem variance_rate {ι : Type*} [Fintype ι] (a : ι→ℝ) (H : ℕ) {h : ℕ} (hp : 0<h) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ x : ℕ in atTop, |variance a H h x-loglogN x*(∑ j,(a j)^2)|≤C := by
  obtain ⟨K,kn,bound⟩ := root_mass H hp
  obtain ⟨D,dn,squares⟩ := invPhi_squares
  refine ⟨K*(∑ j,(a j)^2)+D*(∑ j,a j)^2,by positivity,?_⟩
  filter_upwards [bound] with x hx
  let S := Window H h x
  let A := ∑ j,(a j)^2
  let B := (∑ j,a j)^2
  let u := ∑ q∈S,(invPhi q)^2
  have up : 0≤u := sum_nonneg fun q _ => sq_nonneg _
  have ud : u≤D := squares S (fun q hq => Nat.prime_of_mem_primesLE (mem_filter.mp hq).1)
  change |mass S*A-u*B-loglogN x*A|≤K*A+D*B
  rw [show mass S*A-u*B-loglogN x*A=(mass S-loglogN x)*A-u*B by ring]
  have ap : 0≤A := sum_nonneg fun j _ => sq_nonneg _
  have bp : 0≤B := sq_nonneg _
  apply (abs_sub ..).trans
  rw [abs_mul,abs_of_nonneg ap,abs_of_nonneg (mul_nonneg up bp)]
  exact add_le_add (mul_le_mul_of_nonneg_right hx ap) (mul_le_mul_of_nonneg_right ud bp)

theorem variance_limit {ι : Type*} [Fintype ι] (a : ι→ℝ) (H : ℕ) {h : ℕ} (hp : 0<h) :
    Tendsto (fun x => variance a H h x/loglogN x) atTop (𝓝 (∑ j,(a j)^2)) := by
  obtain ⟨C,cn,bound⟩ := variance_rate a H hp
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have lim : Tendsto (fun x => C/loglogN x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop loglog_top
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [bound,loglog_top.eventually_gt_atTop 0] with x hx xp
  rw [Real.norm_eq_abs,show variance a H h x/loglogN x-(∑ j,(a j)^2)=
    (variance a H h x-loglogN x*(∑ j,(a j)^2))/loglogN x by field_simp,abs_div,abs_of_pos xp]
  exact div_le_div_of_nonneg_right hx xp.le

#print axioms variance_sum
#print axioms variance_rate
#print axioms variance_limit
end
end CunninghamChain.OrbitMoments
