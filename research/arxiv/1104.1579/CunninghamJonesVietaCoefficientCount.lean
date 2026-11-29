import CunninghamJonesVietaOrbits
import CunninghamJonesCarmichaelSplit
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! A uniform count of coefficients admitting a reducible Jones polynomial
in a degree whose common divisor with the Carmichael exponent divides two. -/
namespace CunninghamChain.JonesVieta
open ArithmeticFunction Finset Filter Topology
open scoped Classical

def exceptional (m : ℕ) : Prop := 3 ≤ m ∧ ∃ j : ℕ, 0<j ∧ j.gcd (carmichael m) ∣ 2 ∧
  ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))

theorem orbit_of_exceptional {m : ℕ} (hm : exceptional m) :
    ∃ k r : ℕ, 2≤k ∧ product k (r+1)=m := by
  obtain ⟨bound,j,hj,small,red⟩ := hm
  obtain ⟨u,v,hu,hv,eq,a,b,_,_⟩ := square_split_of_reducible bound hj small red
  obtain ⟨k,hk,conic⟩ := conic_of_congruences hu hv a b
  obtain ⟨n,hn⟩ := orbit_of_conic (by omega) hv conic
  cases n with
  | zero =>
    have := congrArg Prod.fst hn
    simp [orbit] at this
    omega
  | succ r => exact ⟨k,r,hk,by simp [product,hn,eq]⟩

private def code (k r : ℕ) := 2^(r/2)*(2*(k-3)+1)

private def decode (z b : ℕ) : ℕ :=
  let d := z.factorization 2
  product (z/2^d/2+3) (2*d+b+1)

private theorem decode_code {k : ℕ} (hk : 3≤k) (r : ℕ) :
    decode (code k r) (r%2)=product k (r+1) := by
  have odd : ¬2∣2*(k-3)+1 := by omega
  have d : (code k r).factorization 2=r/2 := by
    rw [code,Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd odd,add_zero,Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same]
  unfold decode
  rw [d]
  simp only [code,Nat.mul_div_cancel_left _ (by positivity : 0<2^(r/2))]
  congr 1 <;> omega

private theorem code_bound {N k r : ℕ} (hk : 3≤k) (hm : product k (r+1)≤N) :
    code k r ∈ Icc 1 (2*Nat.nthRoot 3 N) := by
  have root := (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr ((orbit_size hk r).trans hm)
  apply mem_Icc.mpr
  constructor
  · change 0<2^(r/2)*(2*(k-3)+1); positivity
  · have le := Nat.mul_le_mul_left (2^(r/2)) (show 2*(k-3)+1 ≤ 2*(k-1) by omega)
    unfold code
    nlinarith only [root,le]

noncomputable def exceptionsThrough (N : ℕ) := (range (N+1)).filter exceptional

/-- Count coefficients simultaneously over every degree meeting the exponent condition. -/
theorem coefficient_count (N : ℕ) :
    (exceptionsThrough N).card ≤ N.sqrt+4*Nat.nthRoot 3 N := by
  let consecutive := (Icc 1 N.sqrt).image (fun u : ℕ => u*(u+1))
  let other := ((Icc 1 (2*Nat.nthRoot 3 N)) ×ˢ (range 2)).image (fun p : ℕ×ℕ => decode p.1 p.2)
  have cover : exceptionsThrough N ⊆ consecutive ∪ other := by
    intro m mem
    obtain ⟨bound,exc⟩ := mem_filter.mp mem
    have bound := Nat.le_of_lt_succ (mem_range.mp bound)
    obtain ⟨k,r,hk,rfl⟩ := orbit_of_exceptional exc
    by_cases two : k=2
    · subst k
      apply mem_union_left
      have eq : product 2 (r+1)=(r+2)*(r+2+1) := by simp [product,orbit_two,Nat.add_assoc]
      rw [eq] at bound ⊢
      apply mem_image.mpr
      refine ⟨r+2,mem_Icc.mpr ⟨by omega,Nat.le_sqrt.mpr ?_⟩,rfl⟩
      exact (Nat.mul_le_mul_left _ (by omega)).trans bound
    · apply mem_union_right
      apply mem_image.mpr
      have h : 3≤k := by omega
      exact ⟨(code k r,r%2),mem_product.mpr ⟨code_bound h bound,mem_range.mpr (by omega)⟩,
        decode_code h r⟩
  have first : consecutive.card≤N.sqrt := by
    exact card_image_le.trans (by simp)
  have rest : other.card≤4*Nat.nthRoot 3 N := by
    apply card_image_le.trans
    simp only [card_product,Nat.card_Icc,card_range,Nat.add_one_sub_one]
    omega
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add first rest))

/-- The coefficients supporting at least one eligible reducible degree have
ordinary natural density zero. -/
theorem coefficient_density_zero :
    Tendsto (fun N : ℕ => ((exceptionsThrough N).card:ℝ)/N) atTop (𝓝 0) := by
  have sqrt_lim : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (b*b)] with N hN
    exact Nat.le_sqrt.mpr hN
  have real_lim := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp sqrt_lim
  have inv_lim := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp real_lim
  apply squeeze_zero (fun N => by positivity) _ (by simpa using inv_lim.const_mul 5)
  intro N
  have cube := (Nat.pow_nthRoot_le_iff (n:=3) (a:=N)).mpr (Or.inl (by decide))
  have root_le : Nat.nthRoot 3 N≤N.sqrt := by
    apply Nat.le_sqrt'.mpr
    by_cases z : Nat.nthRoot 3 N=0
    · simp [z]
    · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero z) (by decide : 2≤3)).trans cube
  have bound : (exceptionsThrough N).card ≤ 5*N.sqrt := by
    have := coefficient_count N
    omega
  by_cases z : N.sqrt=0
  · rw [z,Nat.mul_zero] at bound
    have h := Nat.eq_zero_of_le_zero bound
    simp [h,z]
  have hp : 0<(N:ℝ) := by
    have : N≠0 := by rintro rfl; exact z rfl
    positivity
  have sp : 0<(N.sqrt:ℝ) := by positivity
  change _ ≤ 5*(N.sqrt:ℝ)⁻¹
  rw [←div_eq_mul_inv,div_le_div_iff₀ hp sp]
  have bs : (N.sqrt:ℝ)*(N.sqrt:ℝ)≤N := by exact_mod_cast Nat.sqrt_le N
  have bc : ((exceptionsThrough N).card:ℝ)≤5*(N.sqrt:ℝ) := by exact_mod_cast bound
  nlinarith only [mul_le_mul_of_nonneg_right bc sp.le,bs]

#print axioms coefficient_density_zero

#print axioms orbit_of_exceptional
#print axioms coefficient_count
end CunninghamChain.JonesVieta
