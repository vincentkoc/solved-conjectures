import Erdos478LinearDegreeSchurBound

/-! A prime avoiding the divisors of B occurs at a root modulo p with
p bounded by the d-th power of an explicit polynomial in d, U and log B. -/
namespace Erdos478.TrimmedSchur
open Finset Polynomial EffectiveResolvent
open scoped Polynomial

def primeBound (d U B : ℕ) := (2*U+2*(nodes d (Nat.log 2 B)+1)^5)^d

theorem primeBound_mono (d U : ℕ) : Monotone (primeBound d U) := by
  intro a b hab
  have h := Nat.log_mono_right (b:=2) hab
  unfold primeBound nodes
  gcongr

theorem factor_count {B : ℕ} (pos : 0 < B) : B.primeFactors.card≤Nat.log 2 B := by
  apply Nat.le_log_of_pow_le (by decide)
  calc
    _ = ∏ _q∈B.primeFactors,2 := by simp
    _ ≤ ∏ q∈B.primeFactors,q := prod_le_prod' fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).two_le
    _ ≤ B := Nat.le_of_dvd pos (Nat.prod_primeFactors_dvd B)

theorem excluded_root {I : Type} [Fintype I] [Nonempty I] (g : ℤ[X]) (a : I → ℂ)
    (roots : g.map (Int.castRingHom ℂ)=∏ i,(X-C (a i))) (U B : ℕ) (hB : 0 < B)
    (ha : ∀ i,‖a i‖≤U) :
    ∃ p≤primeBound (Fintype.card I) U B,p.Prime ∧ ¬p∣B ∧ ∃ x : ZMod p,(g.map (Int.castRingHom (ZMod p))).IsRoot x := by
  classical
  let d := Fintype.card I
  let Q := B.primeFactors
  let N := nodes d Q.card
  let L := (N+1)^5
  let M := U+L
  have mon : g.Monic := (Function.Injective.monic_map_iff (f:=Int.castRingHom ℂ) Int.cast_injective).mpr
    (roots ▸ monic_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _))
  have deg : g.natDegree=d := by rw [←mon.natDegree_map (Int.castRingHom ℂ),roots];simp [d]
  have low (i : ℕ) (_hi : i∈range N) : (N+1)^(5*d)≤(value g M i).natAbs := by
    have h := (eval_size g a roots (M+i) U L ha (by dsimp [M];omega)).1
    simpa only [value,Nat.cast_add,L,pow_mul,d] using h
  obtain ⟨i,hi,p,hp,away⟩ := outside_factor Q (fun _ h ↦ Nat.prime_of_mem_primeFactors h)
    d M Fintype.card_pos g mon deg low
  have hpr := Nat.prime_of_mem_primeFactors hp
  have dv := Nat.dvd_of_mem_primeFactors hp
  have ne := (Nat.mem_primeFactors.mp hp).2.2
  have nle : N≤nodes d (Nat.log 2 B) := by
    dsimp [N,Q,nodes]
    gcongr
    exact factor_count hB
  have il : i≤L := (mem_range.mp hi).le.trans ((Nat.le_succ N).trans (Nat.le_self_pow (by decide : 5≠0) _))
  have max : M+i+U≤2*U+2*(nodes d (Nat.log 2 B)+1)^5 := by
    have h : L≤(nodes d (Nat.log 2 B)+1)^5 := Nat.pow_le_pow_left (Nat.succ_le_succ nle) _
    dsimp [M]
    omega
  have up := (eval_size g a roots (M+i) U 0 ha (by dsimp [M];omega)).2
  have bound := (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) dv).trans
    ((show (value g M i).natAbs≤(M+i+U)^d by simpa only [value,Nat.cast_add,d] using up).trans (Nat.pow_le_pow_left max d))
  refine ⟨p,bound,hpr,fun hd ↦ away (Nat.mem_primeFactors.mpr ⟨hpr,hd,hB.ne'⟩),(M+i:ℕ),?_⟩
  unfold IsRoot
  rw [show ((M+i:ℕ):ZMod p)=Int.castRingHom (ZMod p) ((M+i:ℕ):ℤ) by simp,eval_map_apply]
  apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr
  simpa only [value,Nat.cast_add] using Int.natCast_dvd.mpr dv

def trimmedPrimeMethod : RootPrimeBound where
  bound := primeBound
  mono := primeBound_mono
  prime_root := excluded_root

end Erdos478.TrimmedSchur

#print axioms Erdos478.TrimmedSchur.primeBound
#print axioms Erdos478.TrimmedSchur.primeBound_mono
#print axioms Erdos478.TrimmedSchur.factor_count
#print axioms Erdos478.TrimmedSchur.excluded_root
#print axioms Erdos478.TrimmedSchur.trimmedPrimeMethod
