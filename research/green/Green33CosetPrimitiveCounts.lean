import Green33SignedDifferenceInterval
import Green33PrimitiveSpectrum
import Green33CosetCharacterTransfer
import Green33FourierStability

/-! Count primitive ordered differences within any cyclic coset
of an ordinary finite abelian two-basis. The squared Fourier error
budget is k² + 2k - 2|G| for the full basis. -/
namespace Green33Primitive
open Finset
open scoped Pointwise Classical

/-- Ordered pairs whose difference is a unit in the coordinate group. -/
def primitivePairs {N:ℕ} [NeZero N] (A:Finset (ZMod N)):ℕ:=pairsIn A (units N)

/-- The two bounds retain the positive and negative spectral masses
separately. The subgroup and its translate may depend on the basis. -/
theorem projected_primitive_interval {H:Type} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (N:ℕ) [NeZero N] (large:1<N) (π:H→+ZMod N) (onto:Function.Surjective π) (f:H→+G) (inj:Function.Injective f) (c:G)
    (D:Finset G) (full:D+D=univ) (B:ℕ) (budget:D.card^2+2*D.card≤2*Fintype.card G+B) :
    let A:=cosetLayer f c D
    2*N.totient*A.card^2≤2*N*projectedPairs π A (units N)+2^N.primeFactors.card*N.totient*B ∧
    2*N*projectedPairs π A (units N)+2*N.totient*B≤2*N.totient*A.card^2+2^N.primeFactors.card*N.totient*B := by
  let A:=cosetLayer f c D
  have absent:(0:ZMod N)∉units N:=by
    have _ : Fact (1<N):=⟨large⟩
    simp [units]
  have b:(D.card:ℝ)^2+2*D.card≤2*Fintype.card G+B:=by exact_mod_cast budget
  have global (ξ:AddChar G ℂ) (non:ξ≠0):‖∑ a∈D,ξ a‖≤Real.sqrt B:=by
    have h:=Green33Fourier.character_norm_sq_bound D full ξ non
    apply Real.le_sqrt_of_sq_le
    linarith only [b,h]
  have bound (χ:AddChar (ZMod N) ℂ) (non:χ≠0):‖∑ a∈A,χ (π a)‖^2≤B:=by
    have nz:χ.compAddMonoidHom π≠0:=by
      intro e;apply non;ext y
      obtain ⟨x,rfl⟩:=onto y
      exact congrArg (fun ψ:AddChar H ℂ=>ψ x) e
    have h:=coset_character_bound D (Real.sqrt B) f inj c global (χ.compAddMonoidHom π) nz
    change ‖∑ a∈A,χ (π a)‖≤_ at h
    simpa only [Real.sq_sqrt (Nat.cast_nonneg B)] using pow_le_pow_left₀ (norm_nonneg _) h 2
  let r:=N.primeFactors.card
  have raw:=projected_interval π A (units N) absent ((2:ℝ)^r*(N.totient/N:ℝ)) B (Nat.cast_nonneg B)
    (unit_spectrum N) bound
  simp only [units_card,ZMod.card] at raw
  have positive:0<(N:ℝ):=by exact_mod_cast NeZero.pos N
  obtain ⟨low,high⟩:=raw
  have lo:=mul_le_mul_of_nonneg_left low positive.le
  have hi:=mul_le_mul_of_nonneg_left high positive.le
  field_simp [positive.ne'] at lo hi
  change 2*N.totient*A.card^2≤2*N*projectedPairs π A (units N)+2^r*N.totient*B ∧ _
  constructor
  · exact_mod_cast (show 2*(N.totient:ℝ)*(A.card:ℝ)^2≤2*(N:ℝ)*projectedPairs π A (units N)+(2:ℝ)^r*N.totient*B by
      nlinarith only [lo])
  change 2*N*projectedPairs π A (units N)+2*N.totient*B≤_
  exact_mod_cast (show 2*(N:ℝ)*projectedPairs π A (units N)+2*N.totient*B≤2*N.totient*(A.card:ℝ)^2+(2:ℝ)^r*N.totient*B by
    nlinarith only [hi])


theorem coset_primitive_interval {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (N:ℕ) [NeZero N] (large:1<N) (f:ZMod N→+G) (inj:Function.Injective f) (c:G)
    (D:Finset G) (full:D+D=univ) (B:ℕ) (budget:D.card^2+2*D.card≤2*Fintype.card G+B) :
    let A:=cosetLayer f c D
    2*N.totient*A.card^2≤2*N*primitivePairs A+2^N.primeFactors.card*N.totient*B ∧
    2*N*primitivePairs A+2*N.totient*B≤2*N.totient*A.card^2+2^N.primeFactors.card*N.totient*B := by
  exact projected_primitive_interval N large (AddMonoidHom.id (ZMod N)) Function.surjective_id f inj c D full B budget

/-- Absolute error for a cyclic quotient test, after dividing by its unit density. -/
theorem projection_error {G H:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (M:ℕ+) (large:1<M.val) (π:H→+ZMod M)
    (onto:Function.Surjective π) (f:H→+G) (inj:Function.Injective f) (c:G)
    (D:Finset G) (full:D+D=univ) (B:ℕ) (budget:D.card^2+2*D.card≤2*Fintype.card G+B) :
    let A:=cosetLayer f c D
    |(M:ℝ)*projectedPairs π A (units M)/M.val.totient-(A.card:ℝ)^2|≤(2:ℝ)^M.val.primeFactors.card*B := by
  let A:=cosetLayer f c D
  let u:=projectedPairs π A (units M)
  obtain ⟨lo,hi⟩:=projected_primitive_interval M.val large π onto f inj c D full B budget
  change 2*M.val.totient*A.card^2≤2*M.val*u+2^M.val.primeFactors.card*M.val.totient*B at lo
  change 2*M.val*u+2*M.val.totient*B≤2*M.val.totient*A.card^2+2^M.val.primeFactors.card*M.val.totient*B at hi
  have L:2*(M.val.totient:ℝ)*(A.card:ℝ)^2≤2*(M:ℝ)*u+(2:ℝ)^M.val.primeFactors.card*M.val.totient*B:=by exact_mod_cast lo
  have U:2*(M:ℝ)*u+2*M.val.totient*B≤2*(M.val.totient:ℝ)*(A.card:ℝ)^2+(2:ℝ)^M.val.primeFactors.card*M.val.totient*B:=by exact_mod_cast hi
  have ph:0<(M.val.totient:ℝ):=by exact_mod_cast (Nat.totient_pos.mpr M.pos)
  have non:0≤(2:ℝ)^M.val.primeFactors.card*M.val.totient*B:=by positivity
  change |(M:ℝ)*u/M.val.totient-(A.card:ℝ)^2|≤_
  rw [abs_le];constructor <;> field_simp [ph.ne'] <;> nlinarith only [L,U,non,show 0≤(M.val.totient:ℝ)*B by positivity]

#print axioms projection_error
#print axioms projected_primitive_interval
#print axioms coset_primitive_interval
end Green33Primitive
