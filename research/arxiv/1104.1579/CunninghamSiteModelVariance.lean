import CunninghamPrimeMomentTransfer
import CunninghamLocalSiteMoments
import CunninghamIndependentVariances

/-! Distinct fixed Cunningham sites have diagonal leading covariance.
The finite negative correlation at one prime is summed explicitly. -/
namespace CunninghamChain.OrbitMoments
open Finset PrivateFactors
open scoped Classical
noncomputable section

theorem invPhi_squares : ∃ D : ℝ,0≤D ∧ ∀ S : Finset ℕ,(∀ q∈S,q.Prime) →
    ∑ q∈S,(invPhi q)^2≤D := by
  let f (n : ℕ) := ((n:ℝ)^2)⁻¹
  have sumf : Summable f := Real.summable_nat_pow_inv.mpr (by decide)
  refine ⟨∑' n,f n,tsum_nonneg (fun n => by dsimp [f];positivity),?_⟩
  intro S pr
  have inj : Set.InjOn (fun q : ℕ => q-1) (↑S) := by
    intro q hq t ht eq
    change q-1=t-1 at eq
    have := (pr q hq).pos
    have := (pr t ht).pos
    omega
  have eq (q : ℕ) (hq : q∈S) : (invPhi q)^2=f (q-1) := by
    simp [invPhi,f,Nat.totient_prime (pr q hq),one_div,inv_pow]
  rw [sum_congr rfl eq,←sum_image inj]
  exact sumf.sum_le_tsum _ (fun _ _ => by dsimp [f];positivity)

theorem simulated_decompose {ι : Type*} [Fintype ι] (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ)
    (H h x : ℕ) (ω : UnitDraw (Window H h x)) :
    simulated a b i H h x ω=∑ q : Window H h x,
      increment (q:ℕ) (fun j => residue (b j) (i j) q) a (ω q) := by
  let S := Window H h x
  have ms : mass S=∑ q : S,invPhi q := (sum_coe_sort S (fun q => invPhi q)).symm
  unfold simulated
  change (∑ j,a j*(unitScore S (classes (b j) (i j)) ω-mass S))=_
  simp only [unitScore,classes,mem_singleton,ms,mul_sub,mul_sum,increment,localValue,sum_sub_distrib]
  congr 1
  · rw [sum_comm]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro j _
    split_ifs <;> simp
  · rw [sum_comm]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro j _
    ring

def orbitIncrement {ι : Type*} [Fintype ι] (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ)
    {H h x : ℕ} (q : Window H h x) (z : (ZMod (q:ℕ))ˣ) :=
  increment q (fun j => residue (b j) (i j) q) a z

theorem unit_weight_sum {H h x : ℕ} (q : Window H h x) :
    ∑ z,unitWeight (Window H h x) q z=1 := by
  have pp := Nat.prime_of_mem_primesLE (mem_filter.mp q.2).1
  have p : 0<((q:ℕ).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr pp.pos
  simp [unitWeight,ZMod.card_units_eq_totient,p.ne']

theorem orbit_increment_moments {ι : Type*} [Fintype ι] (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ)
    {H h x : ℕ} (hi : ∀ j,i j∈Icc 1 H) (apart : Function.Injective (fun j => (b j,i j)))
    (q : Window H h x) :
    (∑ z,invPhi q*orbitIncrement a b i q z)=0 ∧
    (∑ z,invPhi q*(orbitIncrement a b i q z)^2)=
      invPhi q*(∑ j,(a j)^2)-(invPhi q*(∑ j,a j))^2 := by
  have qp := Nat.prime_of_mem_primesLE (mem_filter.mp q.2).1
  apply increment_moments
  · intro j
    exact residue_unit (b j) (mem_Icc.mp (hi j)).1 (mem_Icc.mp (hi j)).2 qp (mem_filter.mp q.2).2
  · intro j l eq
    by_contra ne
    have diff : b j=b l → i j≠i l := fun e1 e2 => ne (apart (Prod.ext e1 e2))
    exact roots_distinct (b j) (b l) (hi j) (hi l) diff qp (mem_filter.mp q.2).2 eq

theorem model_mean_variance {ι : Type*} [Fintype ι] (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ)
    (H h x : ℕ) (hi : ∀ j,i j∈Icc 1 H) (apart : Function.Injective (fun j => (b j,i j))) :
    unitAverage (Window H h x) (simulated a b i H h x)=0 ∧
    unitAverage (Window H h x) (fun ω => (simulated a b i H h x ω)^2)=
      mass (Window H h x)*(∑ j,(a j)^2)-
        (∑ q∈Window H h x,(invPhi q)^2)*(∑ j,a j)^2 := by
  let S := Window H h x
  let w := unitWeight S
  let r (q : S) (j : ι) := residue (b j) (i j) q
  let Y (q : S) (z : (ZMod (q:ℕ))ˣ) := increment q (r q) a z
  have norm (q : S) : ∑ z,w q z=1 := unit_weight_sum q
  have each (q : S) :
      (∑ z,w q z*Y q z)=0 ∧ (∑ z,w q z*(Y q z)^2)=
        invPhi q*(∑ j,(a j)^2)-(invPhi q*(∑ j,a j))^2 :=
    orbit_increment_moments a b i hi apart q
  have form : simulated a b i H h x=fun ω => ∑ q : S,Y q (ω q) := funext (simulated_decompose a b i H h x)
  rw [form]
  constructor
  · change productAverage w (fun ω => ∑ q,Y q (ω q))=0
    rw [average_sum]
    apply sum_eq_zero
    intro q _
    have e := average_subset w Y norm {q}
    simpa only [prod_singleton,(each q).1] using e
  · change productAverage w (fun ω => (∑ q,Y q (ω q))^2)=_
    rw [average_square w Y norm (fun q => (each q).1)]
    simp_rw [fun q => (each q).2,mul_pow]
    rw [sum_sub_distrib,←sum_mul,←sum_mul]
    change (∑ q : S,invPhi q)*_-(∑ q : S,(invPhi q)^2)*_=_
    rw [sum_coe_sort S (fun q => invPhi q),sum_coe_sort S (fun q => (invPhi q)^2)]
    rfl

#print axioms simulated_decompose
#print axioms unit_weight_sum
#print axioms orbit_increment_moments
#print axioms invPhi_squares
#print axioms model_mean_variance
end
end CunninghamChain.OrbitMoments
