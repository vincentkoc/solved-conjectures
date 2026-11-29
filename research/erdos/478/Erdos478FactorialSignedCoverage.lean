import Erdos478SimultaneousProductBounds
import Erdos478FactorialSquareRootTwo

/-! # A square-root lower bound from complete coverage after negation -/
namespace Erdos478.SignedProducts

open Finset Filter Real Erdos478.ParityProducts
open Arxiv.«2501.03234».ThetaReciprocalCutoff (discrepancy)
variable {p : ℕ} [Fact p.Prime]

/-- Exactly the nonzero residues are mixed products or negatives of mixed products. -/
theorem signed_factorial_cover (hp : p%2=1) : signs (mixedProducts p)=univ.erase 0 := by
  ext x
  simp only [mem_signs,mem_erase,mem_univ,and_true]
  constructor
  · have nz (y : ZMod p) (h : y∈mixedProducts p) : y≠0 := by
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_mixed.mp h
      exact mul_ne_zero (no_zero hu) (no_zero hv)
    rintro (h|h)
    · exact nz x h
    · simpa using nz (-x) h
  · intro hx
    by_cases even : x.val%2=0
    · exact .inl (even_in_mixed hp hx even)
    · have hi := x.val_lt
      let : NeZero x := ⟨hx⟩
      exact .inr (even_in_mixed hp (neg_ne_zero.mpr hx) (by rw [ZMod.val_neg_of_ne_zero]; omega))

theorem factorial_joint_capacity (hp : p%2=1) :
    5*(2*(mixedProducts p).card+(p-1)) ≤ 6*(imageSize p)^2+30 := by
  have free (x : ZMod p) (hx : x∈parityValues p 0 ∪ parityValues p 1) : -x≠x := by
    have nz : x≠0 := by rcases mem_union.mp hx with h|h <;> exact no_zero h
    have pp := (Fact.out : p.Prime).two_le
    have ht : (2:ZMod p)≠0 := fun eq => Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using eq))
    intro eq
    have z : 2*x=0 := by rw [two_mul]; simpa only [eq] using neg_add_cancel x
    exact (mul_ne_zero ht nz) z
  have b := (factorial_reflected hp).joint_bound free
  have prod : products (parityValues p 0) (parityValues p 1)=mixedProducts p := by
    ext z
    simp [products,mem_mixed]
    grind
  have union : parityValues p 0 ∪ parityValues p 1=allValues p := rfl
  simpa only [prod,signed_factorial_cover hp,card_erase_of_mem (mem_univ (0:ZMod p)),card_univ,ZMod.card,
    union,host_card,imageSize] using b

theorem joint_pointwise (hp : p%2=1) : 35*p ≤ 18*(imageSize p)^2+115 := by
  have b := factorial_joint_capacity hp
  have cover := mixed_pointwise hp
  omega

theorem joint_discrepancy (hp : p%2=1) :
    25*(p:ℝ) ≤ 12*(imageSize p:ℝ)^2+85+10*discrepancy p := by
  have prime := (Fact.out : p.Prime).two_le
  have b := factorial_joint_capacity hp
  have hr : 5*(2*((mixedProducts p).card:ℝ)+((p:ℝ)-1)) ≤ 6*(imageSize p:ℝ)^2+30 := by
    have h : 1≤p := by omega
    exact_mod_cast (show 5*(2*(mixedProducts p).card+(p-1)) ≤ 6*(imageSize p)^2+30 from b)
  linarith only [hr,mixed_discrepancy hp]

theorem factorial_five_over_root_twelve (c : ℝ) (hc : 0≤c) (hgap : 12*c^2<25) :
    ∀ᶠ p : ℕ in atTop ⊓ principal {p : ℕ | p.Prime}, c*sqrt p ≤ (imageSize p:ℝ) := by
  let δ := (25-12*c^2)/12
  have pos : 0<δ := by dsimp [δ]; linarith
  rw [eventually_inf_principal]
  filter_upwards [relative_discrepancy δ pos,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (85/δ),
    eventually_ge_atTop (3:ℕ)] with p disc size hp prime
  have pr : p.Prime := prime
  let : Fact p.Prime := ⟨pr⟩
  have odd : p%2=1 := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have pp : (0:ℝ)<p := by positivity
  have slack : 85≤δ*p := by simpa [mul_comm] using (div_le_iff₀ pos).mp size
  have eq : 25*(p:ℝ)=12*c^2*p+12*δ*p := by dsimp [δ]; ring
  by_contra! small
  have sq := (sq_le_sq₀ (by positivity : 0≤(imageSize p:ℝ)) (mul_nonneg hc (sqrt_nonneg _))).mpr small.le
  rw [mul_pow,sq_sqrt pp.le] at sq
  nlinarith only [joint_discrepancy odd,disc,slack,sq,eq,mul_pos pos pp]

#print axioms signed_factorial_cover
#print axioms factorial_joint_capacity
#print axioms joint_pointwise
#print axioms joint_discrepancy
#print axioms factorial_five_over_root_twelve
end Erdos478.SignedProducts
