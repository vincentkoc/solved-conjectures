import HosoyaQuarticRootObstruction
import HosoyaSignedFibreRecovery

/-! Through degree four every missing value on a polynomially sampled signed
Hosoya orbit has one rejecting modulus coprime to any prescribed integer. -/
namespace Arxiv.«2211.10788».RootObstruction
open Polynomial CongruenceClosure ProgressionClosure Finset
open scoped Classical
noncomputable section

private theorem translated_obstruction {P : ℤ[X]} (hm : P.Monic)
    (hd : P.natDegree≤4) {w : ℤ} (missing : ∀ x : ℤ, P.eval x≠w) :
    ∃ p : ℕ, p.Prime ∧ ∀ x : ℤ, ¬P.eval x ≡ w [ZMOD p] := by
  by_cases zero : P.natDegree=0
  · have eq := eq_C_of_natDegree_eq_zero zero
    let c := P.coeff 0
    have ev (t : ℤ) : P.eval t=c := (congrArg (Polynomial.eval t) eq).trans (eval_C ..)
    have notEq : c≠w := ev 0 ▸ missing 0
    obtain ⟨p,big,pr⟩ := Nat.exists_infinite_primes ((w-c).natAbs+1)
    refine ⟨p,pr,fun x hit => ?_⟩
    have hc : c ≡ w [ZMOD p] := ev x ▸ hit
    have dv := Int.natAbs_dvd_natAbs.mpr hc.dvd
    have le := Nat.le_of_dvd (show 0<(w-c).natAbs by omega) dv
    simp only [Int.natAbs_natCast] at le
    omega
  have hp : 0<P.natDegree := Nat.pos_of_ne_zero zero
  let f := P-C w
  have mon : f.Monic := hm.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hp))
  have deg : f.natDegree=P.natDegree := natDegree_sub_C
  have noRoot (x : ℤ) : f.eval x≠0 := by simpa [f,sub_eq_zero] using missing x
  obtain ⟨p,_,pr,none⟩ := obstruction_prime_above mon (deg ▸ hp) (deg ▸ hd) noRoot 0
  refine ⟨p,pr,fun x eq => none (x:ZMod p) ?_⟩
  have red : ((P.eval x : ℤ) : ZMod p) = (w:ZMod p) := (ZMod.intCast_eq_intCast_iff ..).mpr eq
  simpa [f,eval₂_at_intCast,sub_eq_zero] using red

theorem rejecting_modulus {P : ℤ[X]} (hm : P.Monic) (deg : P.natDegree≤4)
    {d E : ℕ} (hd : 0<d) (he : 0<E) (r : ℕ) (y : ℤ)
    (missing : ∀ x : ℤ, signed (r+d*P.eval x)≠y) :
    ∃ M : ℕ, 0<M ∧ M.Coprime E ∧ ∀ x : ℤ, ¬signed (r+d*P.eval x) ≡ y [ZMOD M] := by
  classical
  let bd : ℕ := y.natAbs+r+2
  let S := (Icc (-(bd:ℤ)) (bd:ℤ)).filter (fun w => signed (r+d*w)=y)
  have obstruction (w : S) : ∃ p : ℕ, p.Prime ∧ ∀ x : ℤ, ¬P.eval x ≡ w.val [ZMOD p] := by
    apply translated_obstruction hm deg
    intro x hx
    exact missing x (hx ▸ (mem_filter.mp w.prop).2)
  choose p pr bad using obstruction
  let D := ∏ w : S, p w
  have dp : 0<D := prod_pos (fun w _ => (pr w).pos)
  obtain ⟨e,_,cop⟩ := exists_coprime_detector (d*D) y he
  have mp : 0<detector (d*D) y e := Nat.mul_pos
    (Nat.zero_lt_of_lt (layer_size (Nat.mul_pos hd dp) y _))
    (Nat.zero_lt_of_lt (layer_size (Nat.mul_pos hd dp) y _))
  refine ⟨_,mp,cop,fun x hit => ?_⟩
  obtain ⟨w,cl,val,small⟩ := recover_signed_parameter hd dp r e y (P.eval x) hit
  have mem : w∈S := by
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ?_,val⟩
    change w.natAbs≤bd at small
    omega
  let i : S := ⟨w,mem⟩
  have dv : p i ∣ D := dvd_prod_of_mem p (mem_univ i)
  exact bad i x (cl.of_dvd (by exact_mod_cast dv))

/-- A single value has an integral parameter exactly when it passes every
congruence test with permitted modulus. The lower coefficients, target and parameter may be arbitrary integers. -/
theorem polynomial_local_global {P : ℤ[X]} (hm : P.Monic) (deg : P.natDegree≤4)
    {d E : ℕ} (hd : 0<d) (he : 0<E) (r : ℕ) (y : ℤ) :
    (∀ M : ℕ, 0<M → M.Coprime E → ∃ x : ℤ, signed (r+d*P.eval x) ≡ y [ZMOD M]) ↔
      ∃ x : ℤ, signed (r+d*P.eval x)=y := by
  constructor
  · intro hits
    by_contra! noHit
    obtain ⟨M,mp,cop,none⟩ := rejecting_modulus hm deg hd he r y noHit
    obtain ⟨x,h⟩ := hits M mp cop
    exact none x h
  · rintro ⟨x,h⟩ M _ _
    exact ⟨x,h ▸ Int.ModEq.refl _⟩

#print axioms rejecting_modulus
#print axioms polynomial_local_global
end
end Arxiv.«2211.10788».RootObstruction
