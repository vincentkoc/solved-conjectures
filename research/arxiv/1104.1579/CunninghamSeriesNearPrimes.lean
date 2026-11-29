import CunninghamSeriesLogRemainders

/-! A cardinality bound for the logarithmic singularity just above k.
No short-interval prime number theorem is used. -/
namespace CunninghamChain.SeriesDeficit
open Real Finset

theorem sparse_sqrt_sum (I : Finset ℕ) :
    ∑ j∈I,(Real.sqrt ((j:ℝ)+1))⁻¹ ≤ 3*Real.sqrt I.card := by
  rcases I.eq_empty_or_nonempty with emp|ne
  · simp [emp]
  let c := I.card
  let J := I.filter fun j => j<c
  let f (j : ℕ) := (Real.sqrt ((j:ℝ)+1))⁻¹
  have cp : 0<(c:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  have sp := Real.sqrt_pos.mpr cp
  have sub : J⊆I := filter_subset ..
  have small : J⊆range c := fun j h => mem_range.mpr (mem_filter.mp h).2
  have before := (sum_le_sum_of_subset_of_nonneg (f:=f) small (by intros;dsimp [f];positivity)).trans
    (reciprocal_sqrt_sum c)
  have one (j : ℕ) (h : j∈I \ J) : f j ≤ (Real.sqrt c)⁻¹ := by
    have pair := mem_sdiff.mp h
    have le : c≤j := by by_contra! bad;exact pair.2 (mem_filter.mpr ⟨pair.1,bad⟩)
    apply inv_anti₀ sp
    exact Real.sqrt_le_sqrt (by exact_mod_cast le.trans (Nat.le_succ _))
  have after := sum_le_sum one
  rw [sum_const,nsmul_eq_mul] at after
  have cnt : (((I \ J).card:ℕ):ℝ) ≤ c := by exact_mod_cast card_le_card (sdiff_subset : I \ J⊆I)
  have endcap := after.trans (mul_le_mul_of_nonneg_right cnt (inv_nonneg.mpr sp.le))
  have cancel : (c:ℝ)*(Real.sqrt c)⁻¹=Real.sqrt c := by
    apply (mul_left_inj' sp.ne').mp
    field_simp
    nlinarith only [Real.sq_sqrt cp.le]
  rw [cancel] at endcap
  change (∑ j∈I,f j)≤3*Real.sqrt c
  rw [←sum_sdiff sub]
  linarith

theorem near_log_sum {k : ℕ} (Q : Finset ℕ) (rangeQ : ∀ p∈Q,k<p ∧ p≤2*k) :
    (∑ p∈Q,-log (1-(k:ℝ)/p))≤6*Real.sqrt (2*(k:ℝ))*Real.sqrt Q.card := by
  let d (p : ℕ) := p-(k+1)
  let I := Q.image d
  have inj : (Q:Set ℕ).InjOn d := by
    intro x hx y hy eq;have := (rangeQ x hx).1;have := (rangeQ y hy).1
    dsimp [d] at eq;omega
  have cardI : I.card=Q.card := card_image_of_injOn inj
  have pt (p : ℕ) (h : p∈Q) : -log (1-(k:ℝ)/p) ≤
      (2*Real.sqrt (2*(k:ℝ)))*(Real.sqrt ((d p:ℝ)+1))⁻¹ := by
    obtain ⟨lo,hi⟩ := rangeQ p h
    have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
    have gap : (d p:ℝ)+1=(p:ℝ)-k := by dsimp [d];rw [Nat.cast_sub (by omega : k+1≤p)];push_cast;ring
    have gp : 0<(p:ℝ)-k := sub_pos.mpr (by exact_mod_cast lo)
    have sp := Real.sqrt_pos.mpr gp
    have eq : 1-(k:ℝ)/p=((Real.sqrt p/Real.sqrt ((p:ℝ)-k))⁻¹)^2 := by
      rw [inv_div,div_pow,Real.sq_sqrt gp.le,Real.sq_sqrt pp.le]
      field_simp
    rw [eq,log_pow,log_inv,gap]
    have pos : 0<Real.sqrt p/Real.sqrt ((p:ℝ)-k) := div_pos (Real.sqrt_pos.mpr pp) sp
    have bound := log_le_sub_one_of_pos pos
    have pcap := Real.sqrt_le_sqrt (by exact_mod_cast hi : (p:ℝ)≤2*k)
    have term := div_le_div_of_nonneg_right pcap sp.le
    rw [←div_eq_mul_inv,mul_div_assoc]
    push_cast only [Nat.cast_ofNat]
    linarith only [bound,term]
  have sumPt := sum_le_sum pt
  rw [←mul_sum] at sumPt
  have tot := sparse_sqrt_sum I
  rw [Finset.sum_image inj,cardI] at tot
  exact sumPt.trans ((mul_le_mul_of_nonneg_left tot (by positivity)).trans_eq (by ring))
#print axioms near_log_sum
end CunninghamChain.SeriesDeficit
