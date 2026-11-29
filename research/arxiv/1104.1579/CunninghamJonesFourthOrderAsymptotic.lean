import CunninghamJonesFourthOrderFamily
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The sharp cube-root main term and a fifth-root error for the fourth-order stratum. -/
namespace CunninghamChain.JonesShiftedFour
open Filter Topology
open Finset
open scoped Classical

private def code (k r : ℕ) := 2^(r/5)*(2*(k-1)+1)

private def decode (z i : ℕ) (b : Bool) : ℕ :=
  let e := z.factorization 2
  let k := z/2^e/2+1
  product k (if b then k+1 else k-1) (5*e+i+2)

private theorem decode_code {k : ℕ} (hk : 0<k) (r : ℕ) (b : Bool) :
    decode (code k r) (r%5) b = product k (if b then k+1 else k-1) (r+2) := by
  have odd : ¬2∣2*(k-1)+1 := by omega
  have e : (code k r).factorization 2=r/5 := by
    rw [code,Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd odd,add_zero,Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same]
  unfold decode
  rw [e]
  simp only [code,Nat.mul_div_cancel_left _ (by positivity : 0<2^(r/5))]
  rw [show (2*(k-1)+1)/2+1=k by omega,show 5*(r/5)+r%5+2=r+2 by omega]

private theorem code_bound {N k s r : ℕ} (hk : 0<k) (hs : 1<s) (edge : s=k+1 ∨ s+1=k)
    (bound : product k s (r+2) ≤ N) : code k r ∈ Icc 1 (3*Nat.nthRoot 5 N) := by
  have root := (Nat.le_nthRoot_iff (by decide : 5≠0)).mpr ((orbit_size hk hs edge r).trans bound)
  apply mem_Icc.mpr
  refine ⟨by change 0 < 2^(r/5)*(2*(k-1)+1); positivity,?_⟩
  have le := Nat.mul_le_mul_left (2^(r/5)) (show 2*(k-1)+1 ≤ 3*max 1 (k-1) by omega)
  unfold code
  nlinarith only [root,le]

noncomputable def exceptionsThrough (N : ℕ) := (range (N+1)).filter exceptional
noncomputable def outsideCubics (N : ℕ) :=
  (exceptionsThrough N).filter (fun m => ∀ u, 1<u → cubic u ≠ m)

/-- At most thirty times the integer fifth root many coefficients occur outside
the explicitly reducible cubic family, across all positive degrees. -/
theorem outside_cubic_count (N : ℕ) : (outsideCubics N).card ≤ 30*Nat.nthRoot 5 N := by
  let ids := (Icc 1 (3*Nat.nthRoot 5 N)) ×ˢ ((range 5) ×ˢ (univ : Finset Bool))
  let cover := ids.image (fun x : ℕ×ℕ×Bool => decode x.1 x.2.1 x.2.2)
  have incl : outsideCubics N ⊆ cover := by
    intro m mem
    obtain ⟨hm,nc⟩ := mem_filter.mp mem
    obtain ⟨bd,ex⟩ := mem_filter.mp hm
    have limit : m ≤ N := by simpa only [mem_range,Nat.lt_succ_iff] using bd
    obtain ⟨k,s,r,hk,hs,edge,prod⟩ := tail_of_exceptional ex nc
    have c := code_bound hk hs edge (prod ▸ limit)
    obtain ⟨b,hb⟩ : ∃ b : Bool, (if b then k+1 else k-1)=s := by
      rcases edge with h|h
      · exact ⟨true,h.symm⟩
      · exact ⟨false,by simpa using (show k-1=s by omega)⟩
    refine mem_image.mpr ⟨(code k r,r%5,b),mem_product.mpr ⟨c,mem_product.mpr ⟨mem_range.mpr (show r%5<5 by omega),mem_univ _⟩⟩,?_⟩
    exact (decode_code hk r b).trans (hb ▸ prod)
  apply (card_le_card incl).trans (card_image_le.trans ?_)
  simp [ids]
  omega

private theorem cubic_bounds {u : ℕ} (hu : 1<u) : (u-1)^3<cubic u ∧ cubic u ≤ u^3 := by
  have uz : u-1+1=u := Nat.sub_add_cancel (by omega)
  generalize u-1=b at uz ⊢
  unfold cubic
  subst u
  simp only [Nat.add_sub_cancel]
  constructor <;> nlinarith

/-- Leading cube-root term with an explicit fifth-root error. -/
theorem coefficient_count (N : ℕ) :
    Nat.nthRoot 3 N-1 ≤ (exceptionsThrough N).card ∧
    (exceptionsThrough N).card ≤ Nat.nthRoot 3 N+30*Nat.nthRoot 5 N := by
  let U := Nat.nthRoot 3 N
  have U3 : U^3 ≤ N := (Nat.pow_nthRoot_le_iff (n:=3) (a:=N)).mpr (Or.inl (by decide))
  have strict (u v : ℕ) (hu : 1<u) (lt : u<v) : cubic u<cubic v := by
    exact (cubic_bounds hu).2.trans_lt ((Nat.pow_le_pow_left (show u ≤ v-1 by omega) _).trans_lt (cubic_bounds (by omega : 1<v)).1)
  constructor
  · let low := (Icc 2 U).image cubic
    have subset : low ⊆ exceptionsThrough N := by
      intro m mem
      obtain ⟨u,hu,rfl⟩ := mem_image.mp mem
      obtain ⟨lo,hi⟩ := mem_Icc.mp hu
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((cubic_bounds lo).2.trans ((Nat.pow_le_pow_left hi _).trans U3))),cubic_exceptional lo⟩
    have inj : Set.InjOn cubic (Icc 2 U : Finset ℕ) := by
      intro a ha b hb eq
      obtain ⟨a₂,_⟩ := mem_Icc.mp ha
      obtain ⟨b₂,_⟩ := mem_Icc.mp hb
      rcases lt_trichotomy a b with lt|same|gt
      · exact False.elim ((strict _ _ a₂ lt).ne eq)
      · exact same
      · exact False.elim ((strict _ _ b₂ gt).ne eq.symm)
    have card : low.card=U-1 := by
      change ((Icc 2 U).image cubic).card=U-1
      rw [Finset.card_image_of_injOn inj,Nat.card_Icc]
      omega
    exact card ▸ card_le_card subset
  · let cubics := (Icc 2 (U+1)).image cubic
    have incl : exceptionsThrough N ⊆ cubics ∪ outsideCubics N := by
      intro m mem
      by_cases witness : ∃ u, 1<u ∧ cubic u=m
      · obtain ⟨u,hu,rfl⟩ := witness
        have bound := mem_range.mp (mem_filter.mp mem).1
        have limit : (u-1)^3 ≤ N := by have := (cubic_bounds hu).1; omega
        have t : u-1 ≤ U := (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr limit
        exact mem_union_left _ (mem_image.mpr ⟨u,mem_Icc.mpr ⟨hu,by omega⟩,rfl⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,fun u hu eq => witness ⟨u,hu,eq⟩⟩)
    have bound : cubics.card ≤ U := by
      apply card_image_le.trans
      rw [Nat.card_Icc]
      omega
    exact (card_le_card incl).trans ((card_union_le ..).trans (Nat.add_le_add bound (outside_cubic_count N)))

#print axioms outside_cubic_count
#print axioms coefficient_count

private theorem brackets (k N : ℕ) (hk : k≠0) :
    (Nat.nthRoot k N:ℝ) ≤ (N:ℝ)^((k:ℝ)⁻¹) ∧
    (N:ℝ)^((k:ℝ)⁻¹) ≤ (Nat.nthRoot k N:ℝ)+1 := by
  have lower : (Nat.nthRoot k N:ℝ)^k ≤ (N:ℝ) := by
    exact_mod_cast (Nat.pow_nthRoot_le_iff (n:=k) (a:=N)).mpr (Or.inl hk)
  have upper : (N:ℝ) ≤ ((Nat.nthRoot k N:ℝ)+1)^k := by exact_mod_cast (Nat.lt_pow_nthRoot_add_one hk N).le
  constructor
  · simpa only [Real.pow_rpow_inv_natCast (Nat.cast_nonneg (Nat.nthRoot k N)) hk] using
      Real.rpow_le_rpow (by positivity) lower (show 0 ≤ (k:ℝ)⁻¹ by positivity)
  · simpa only [Real.pow_rpow_inv_natCast (show (0:ℝ) ≤ (Nat.nthRoot k N:ℝ)+1 by positivity) hk] using
      Real.rpow_le_rpow (by positivity) upper (show 0 ≤ (k:ℝ)⁻¹ by positivity)

private theorem limit_of_bounds (C : ℕ → ℕ) (bounds : ∀ N, Nat.nthRoot 3 N-1 ≤ C N ∧
    C N ≤ Nat.nthRoot 3 N+30*Nat.nthRoot 5 N) :
    Tendsto (fun N : ℕ => (C N:ℝ)/(N:ℝ)^((3:ℝ)⁻¹)) atTop (𝓝 1) := by
  have decay (a : ℝ) (pos : 0<a) :
      Tendsto (fun N : ℕ => (N:ℝ)^(-a)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop pos).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lo := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub ((decay _ (by norm_num : 0<(3:ℝ)⁻¹)).const_mul 2)
  have up := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).add ((decay _ (by norm_num : 0<(2/15:ℝ))).const_mul 30)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using lo) (by simpa using up)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have pos : 0<(N:ℝ) := by exact_mod_cast hN
    have root := (brackets 3 N (by decide)).2
    have b : Nat.nthRoot 3 N ≤ C N+1 := by have := (bounds N).1; omega
    have cast : (Nat.nthRoot 3 N:ℝ) ≤ (C N:ℝ)+1 := by exact_mod_cast b
    change 1-2*(N:ℝ)^(-(3:ℝ)⁻¹) ≤ _
    rw [Real.rpow_neg pos.le,le_div_iff₀ (Real.rpow_pos_of_pos pos _)]
    field_simp
    norm_num at root
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have pos : 0<(N:ℝ) := by exact_mod_cast hN
    have a := (brackets 3 N (by decide)).1
    have b := (brackets 5 N (by decide)).1
    have cast : (C N:ℝ) ≤ (Nat.nthRoot 3 N:ℝ)+30*(Nat.nthRoot 5 N:ℝ) := by exact_mod_cast (bounds N).2
    change _ ≤ 1+30*(N:ℝ)^(-(2/15:ℝ))
    rw [div_le_iff₀ (Real.rpow_pos_of_pos pos _),add_mul,one_mul,mul_assoc,←Real.rpow_add pos]
    norm_num at a b ⊢
    linarith

/-- The number of coefficients attaining the minimal shifted gcd is asymptotic to the cube root of N. -/
theorem coefficient_asymptotic :
    Tendsto (fun N : ℕ => ((exceptionsThrough N).card:ℝ)/(N:ℝ)^((3:ℝ)⁻¹)) atTop (𝓝 1) :=
  limit_of_bounds _ coefficient_count

#print axioms coefficient_asymptotic
end CunninghamChain.JonesShiftedFour
