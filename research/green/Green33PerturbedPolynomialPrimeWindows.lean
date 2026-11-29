import Green33PolynomialPerturbationCutoff
import Green33PolynomialDensityFromBlocks
import Green33SquareFiberReadout

/-! Polynomial-square size sequences with a perturbation little-o of the
square root of size, at any fixed odd prime divisor of the group order. -/
namespace Green33PolynomialBudgets
open Finset Filter Polynomial Green33SquareRootSieve Green33AbelianDefect Green33CoreSpectrum
open scoped Classical Topology

/-- Both the observed size and the allowed deficit may vary. For a
perturbation o(P(n)), the local bound on hits is still independent of the block width. -/
theorem perturbed_prime_blocks (P:ℕ[X]) (degree:0<P.natDegree) (a:ℕ) (ap:0<a)
    (k D:ℕ→ℕ) (upper:∀ n,k n≤a*(P.eval n)^2+D n) (lower:∀ n,a*(P.eval n)^2≤k n+D n)
    (tiny:Tendsto (fun n:ℕ=>(D n:ℝ)/((P.eval n:ℕ):ℝ)) atTop (𝓝 0)) {p:ℕ} (prime:p.Prime) (odd:Odd p) :
    ∃ M:ℕ,∀ L:ℕ,∃ C:ℕ,0<C ∧ ∀ H b:ℕ,C*(H+1)≤b^P.natDegree →
      hitCount (fun H n=>occursAt H p (k n)) H b L≤M := by
  classical
  let pn:ℕ+:=⟨p,prime.pos⟩
  let F:=Finset (Freq (ZMod pn))
  let J:=Fintype.card (Freq (ZMod pn))
  let half:=cyclic_half pn odd
  let T (S:F):ℂ:=(Real.sqrt (a:ℝ):ℂ)*mask (pattern S) 1
  let U (S:F):ℂ:=mask (offset half S) 1
  let Q:=P.map (Nat.castRingHom ℤ)
  have deg:Q.natDegree=P.natDegree:=natDegree_map_eq_of_injective (by exact Nat.cast_injective) _
  have nz:(1:ZMod pn)≠0:=by
    have ep:1<Fintype.card (ZMod pn):=by rw [ZMod.card];exact prime.one_lt
    let : Nontrivial (ZMod pn):=Fintype.one_lt_card_iff_nontrivial.mp ep
    exact one_ne_zero
  have integral:IsIntegral ℤ (Real.sqrt (a:ℝ):ℂ):=by
    refine .of_pow (by decide : 0<2) ?_
    rw [←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
    exact isIntegral_natCast _
  refine ⟨Fintype.card F*P.natDegree,fun L=>?_⟩
  have each (S:F):=let z:=mask_integrals S half 1 nz
    block_separation Q (by omega) (T S) (U S) (integral.mul z.1) z.2 L
  choose δ dp blocks using each
  choose B bn near using fun S:F=>amplitude_cutoff J (dp S)
  obtain ⟨C0,readout⟩:=class_tube_readout a ap prime odd
  let K:=C0+1+∑ S:F,B S
  have high0:C0≤K:=by dsimp [K];omega
  have highB (S:F):B S≤K:=by
    have h:B S≤∑ S:F,B S:=single_le_sum (fun i _=>Nat.zero_le (B i)) (mem_univ S)
    dsimp [K];omega
  obtain ⟨C,cp,cut⟩:=combined_cutoff P degree D tiny K (by dsimp [K];omega)
  refine ⟨C,cp,fun H b high=>?_⟩
  let A (S:F):=(range L).filter (fun i=>closeValue Q (T S) (U S) (δ S) (b+i))
  have ev (n:ℕ):Q.eval (n:ℤ)=P.eval n:=by
    change (P.map (Nat.castRingHom ℤ)).eval ((Nat.castRingHom ℤ) n)=(Nat.castRingHom ℤ) (P.eval n)
    rw [eval_map,eval₂_at_apply]
  have sub:(range L).filter (fun i=>occursAt H p (k (b+i)))⊆univ.biUnion A:=by
    intro i hi
    obtain ⟨idx,hit⟩:=mem_filter.mp hi
    let n:=b+i
    have scale:=cut H b high n (Nat.le_add_right _ _)
    obtain ⟨S,z,good⟩:=readout H (D n) (P.eval n) (k n)
      ((Nat.mul_le_mul_right _ high0).trans scale) (upper n) (lower n) hit
    have shr:=near S (H+D n) (P.eval n) ((Nat.mul_le_mul_right _ (highB S)).trans scale)
    push_cast at shr
    refine mem_biUnion.mpr ⟨S,mem_univ _,mem_filter.mpr ⟨idx,z,?_⟩⟩
    change ‖(z:ℂ)-(Q.eval (n:ℤ):ℤ)*T S-U S‖<δ S
    rw [ev,Int.cast_natCast]
    exact good.trans_lt shr
  exact (card_le_card sub).trans ((card_biUnion_le ..).trans (calc
    _ ≤ ∑ _S:F,P.natDegree := sum_le_sum (fun S _=>(blocks S b).trans_eq deg)
    _ = _ := by simp))

theorem perturbed_prime_density (P:ℕ[X]) (degree:0<P.natDegree) (a:ℕ) (ap:0<a)
    (k D:ℕ→ℕ) (upper:∀ n,k n≤a*(P.eval n)^2+D n) (lower:∀ n,a*(P.eval n)^2≤k n+D n)
    (tiny:Tendsto (fun n:ℕ=>(D n:ℝ)/((P.eval n:ℕ):ℝ)) atTop (𝓝 0)) {p:ℕ} (prime:p.Prime) (odd:Odd p)
    (H b:ℕ→ℕ) (small:Tendsto (fun V:ℕ=>(H V:ℝ)/(V:ℝ)^P.natDegree) atTop (𝓝 0)) :
    Tendsto (fun V:ℕ=>(hitCount (fun h n=>occursAt h p (k n)) (H V) (b V) V:ℝ)/V) atTop (𝓝 0) :=
  vanishing_from_blocks _ _ degree (perturbed_prime_blocks P degree a ap k D upper lower tiny prime odd) H b small

#print axioms perturbed_prime_blocks
#print axioms perturbed_prime_density
end Green33PolynomialBudgets
