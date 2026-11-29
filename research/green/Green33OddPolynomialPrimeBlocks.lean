import Green33OddCurvatureBlocks
import Green33OddDegreeReadout
import Green33PolynomialPerturbationCutoff
import Green33PolynomialDensityFromBlocks

/-! Fixed-prime quotient estimates along sizes of odd polynomial degree. -/
namespace Green33PolynomialCurvature
open Finset Polynomial Filter Green33PolynomialBudgets Green33SquareRootSieve Green33AbelianDefect Green33CoreSpectrum
open scoped Classical Topology

private theorem root_scale (A:ℕ[X]) (m:ℕ) (deg:A.natDegree=2*m+1) (n:ℕ) :
    (n:ℝ)^m*Real.sqrt n≤Real.sqrt ((A.eval n:ℕ):ℝ) := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),←pow_mul,←pow_succ]
  have h:=power_le_eval A (by intro e;simp [e] at deg) n
  rw [deg,mul_comm 2 m] at h
  exact_mod_cast h

/-- A fixed number of witnesses per block once the starting index
dominates the variable deficit on the curvature scale b^m. -/
theorem odd_prime_blocks (A:ℕ[X]) (m:ℕ) (mp:0 < m) (deg:A.natDegree=2*m+1)
    (k D:ℕ→ℕ) (hi:∀ n,k n≤A.eval n+D n) (lo:∀ n,A.eval n≤k n+D n)
    (tiny:Tendsto (fun n:ℕ=>(D n:ℝ)/(n:ℝ)^m) atTop (𝓝 0)) {p:ℕ} (prime:p.Prime) (odd:Odd p) :
    ∃ M:ℕ,∀ L:ℕ,∃ C:ℕ,0<C ∧ ∀ H b:ℕ,C*(H+1)≤b^m →
      hitCount (fun h n=>occursAt h p (k n)) H b L≤M := by
  classical
  let pn:ℕ+:=⟨p,prime.pos⟩
  let F:=Finset (Freq (ZMod pn))
  let J:=Fintype.card (Freq (ZMod pn))
  let half:=cyclic_half pn odd
  let T (S:F):ℂ:=mask (pattern S) 1
  let U (S:F):ℂ:=mask (offset half S) 1
  let Q:=A.map (Nat.castRingHom ℝ)
  have qd:Q.natDegree=A.natDegree:=natDegree_map_eq_of_injective (by exact Nat.cast_injective) _
  have ql:0<Q.leadingCoeff:=by
    change 0<(A.map (Nat.castRingHom ℝ)).leadingCoeff
    rw [leadingCoeff_map_of_injective (by exact Nat.cast_injective)]
    have az:A≠0:=by intro h;rw [h,natDegree_zero] at deg;omega
    have al:0<A.leadingCoeff:=Nat.pos_of_ne_zero (leadingCoeff_ne_zero.mpr az)
    change 0 < (A.leadingCoeff:ℝ)
    exact Nat.cast_pos.mpr al
  have nz:(1:ZMod pn)≠0:=by
    have large:1<Fintype.card (ZMod pn):=by rw [ZMod.card];exact prime.one_lt
    let : Nontrivial (ZMod pn):=Fintype.one_lt_card_iff_nontrivial.mp large
    exact one_ne_zero
  obtain ⟨C0,readout⟩:=real_tube prime odd
  refine ⟨Fintype.card F*(m+1),fun L=>?_⟩
  have each (S:F):=odd_pattern_blocks Q m mp (qd.trans deg) ql (T S) (U S) (mask_integrals S half 1 nz).2 L
  choose δ dp blk using each
  choose N tail using fun S:F=>eventually_atTop.mp (blk S)
  choose B bn shr using fun S:F=>amplitude_cutoff J (dp S)
  let K:=C0+1+∑ S:F,B S
  have kc:C0≤K:=by dsimp [K];omega
  have kb (S:F):B S≤K:=by
    have h:B S≤∑ S:F,B S:=single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ S)
    dsimp [K];omega
  have pm:(X^m:ℕ[X]).natDegree=m:=natDegree_X_pow m
  obtain ⟨C,cp,all⟩:=combined_cutoff (X^m) (by rw [pm];exact mp) D (by simpa using tiny) K (by dsimp [K];omega)
  simp only [pm,eval_pow,eval_X] at all
  let cut:=1+∑ S:F,N S
  refine ⟨C+cut^m+1,by omega,fun H b high=>?_⟩
  have bound:C+cut^m+1≤b^m:=(Nat.le_mul_of_pos_right _ (Nat.succ_pos H)).trans high
  have cb:cut < b:=by by_contra! h;have:=Nat.pow_le_pow_left h m;omega
  have bb (S:F):N S≤b:=by
    have h:N S≤∑ S:F,N S:=single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ S)
    dsimp [cut] at cb;omega
  have ev (n:ℕ):Q.eval (n:ℝ)=((A.eval n:ℕ):ℝ):=by
    change (A.map (Nat.castRingHom ℝ)).eval ((Nat.castRingHom ℝ) n)=(Nat.castRingHom ℝ) (A.eval n)
    rw [eval_map,eval₂_at_apply]
  let E (S:F):=(range L).filter (nearValue Q (T S) (U S) (δ S) b)
  have sub:(range L).filter (fun i=>occursAt H p (k (b+i)))⊆univ.biUnion E:=by
    intro i fi
    obtain ⟨idx,hit⟩:=mem_filter.mp fi
    let n:=b+i
    have np:0<n:=by dsimp [n];omega
    have highN:=all H b ((Nat.mul_le_mul_right _ (show C≤C+cut^m+1 by omega)).trans high) n (Nat.le_add_right ..)
    have root:=root_scale A m deg n
    have sn:1≤Real.sqrt (n:ℝ):=Real.one_le_sqrt.mpr (by exact_mod_cast np)
    have len:(n:ℝ)^m≤Real.sqrt ((A.eval n:ℕ):ℝ):=(le_mul_of_one_le_right (by positivity) sn).trans root
    have enough:(C0:ℝ)*((H:ℝ)+D n+1)≤Real.sqrt ((A.eval n:ℕ):ℝ):=by
      apply le_trans _ len;exact_mod_cast (Nat.mul_le_mul_right _ kc).trans highN
    have close:|(k n:ℝ)-(Real.sqrt ((A.eval n:ℕ):ℝ))^2|≤D n:=by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)];apply abs_le.mpr
      have l:((A.eval n:ℕ):ℝ)≤k n+D n:=by exact_mod_cast lo n
      have u:(k n:ℝ)≤((A.eval n:ℕ):ℝ)+D n:=by exact_mod_cast hi n
      constructor <;> linarith
    obtain ⟨S,z,hz⟩:=readout H (D n) _ _ enough close hit
    have tinyS:=shr S (H+D n) (n^m) ((Nat.mul_le_mul_right _ (kb S)).trans highN)
    push_cast at tinyS
    refine mem_biUnion.mpr ⟨S,mem_univ _,mem_filter.mpr ⟨idx,z,?_⟩⟩
    rw [show (b:ℝ)+i=(n:ℝ) by simp [n],ev]
    have product:(n:ℝ)^m*Real.sqrt (b:ℝ)≤Real.sqrt ((A.eval n:ℕ):ℝ):=by
      apply le_trans _ root
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) (by positivity)
      exact_mod_cast Nat.le_add_right b i
    have posn:0<(n:ℝ)^m:=pow_pos (by exact_mod_cast np) _
    have posa:0<Real.sqrt ((A.eval n:ℕ):ℝ):=posn.trans_le len
    have step:Real.sqrt (b:ℝ)*((J:ℝ)*(((H:ℝ)+D n+6)/2)/Real.sqrt ((A.eval n:ℕ):ℝ))≤
        (J:ℝ)*(((H:ℝ)+D n+6)/2)/(n:ℝ)^m:=by
      apply (le_div_iff₀ posn).mpr
      rw [mul_div_assoc',div_mul_eq_mul_div]
      apply (div_le_iff₀ posa).mpr
      nlinarith only [mul_le_mul_of_nonneg_right product (show 0≤(J:ℝ)*(((H:ℝ)+D n+6)/2) by positivity)]
    exact (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)).trans (step.trans tinyS.le)
  exact (card_le_card sub).trans ((card_biUnion_le ..).trans (calc
    _ ≤ ∑ _S:F,(m+1) := sum_le_sum (fun S _=>tail S b (bb S))
    _ = _ := by simp))

#print axioms odd_prime_blocks
end Green33PolynomialCurvature
