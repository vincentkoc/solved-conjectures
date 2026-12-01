import CunninghamJonesQuarticOddDiscriminants
import CunninghamJonesTwoSignedDiscriminants

/-! Eight quadratic characters distinguish every pair of shift counters in distinct classes modulo fifteen. -/
namespace CunninghamChain.JonesQuarticBanks
open Finset QuarticGalois
noncomputable section

def modulus : Fin 8 → ℕ := ![7,11,31,41,61,151,331,1321]
def plusMask : Fin 8 → ℕ := ![766958445,623462994,138547332,212019402,781424050,179836272,159093495,869930285]
def minusMask : Fin 8 → ℕ := ![306783378,450278829,935194491,861722421,292055629,893905551,914648328,203811538]

def scaledResidue (q : Fin 8) (x : ZMod (modulus q)) :=
  let b := 4*x+2
  256*b^3-609*b^2+792*b-432

def phase (q : Fin 8) (i : Fin 30) : ZMod (modulus q) :=
  if (plusMask q).testBit i.val then 1 else if (minusMask q).testBit i.val then -1 else 0

theorem moduli_prime : ∀ q : Fin 8, (modulus q).Prime := by decide +kernel
theorem modulus_parity : ∀ q : Fin 8, 2*((modulus q-1)/2)=modulus q-1 ∧ 0<(modulus q-1)/2 := by decide +kernel
theorem period_thirty : ∀ q : Fin 8,(4:ZMod (modulus q))^30=1 := by decide +kernel
theorem different_units : ∀ q : Fin 8,(-1:ZMod (modulus q))≠1 ∧ (-1:ZMod (modulus q))≠0 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem phase_table : ∀ q : Fin 8, ∀ i : Fin 30,
    (scaledResidue q (4^i.val))^((modulus q-1)/2)=phase q i := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 3000000 in
theorem phase_separation : ∀ i j : Fin 30, i.val%15≠j.val%15 →
    ∃ q : Fin 8, phase q i*phase q j= -1 := by decide +kernel

def residue (n : ℕ) : Fin 30 := ⟨n%30,Nat.mod_lt _ (by decide)⟩

theorem phase_actual (q : Fin 8) (u k : ℕ) :
    (27*(disc u k:ZMod (modulus q)))^((modulus q-1)/2)=phase q (residue (u+k)) := by
  let c : ℤ := constant u k
  have eq : 27*disc u k=256*(3*c)^3-609*(3*c)^2+792*(3*c)-432 := by unfold disc discriminant c;ring
  have du : (2:ℤ)^(2*u+1+2*k)=2*(4:ℤ)^(u+k) := by
    rw [show 2*u+1+2*k=2*(u+k)+1 by omega,pow_succ,pow_mul];ring
  rw [show 3*c=2*((2:ℤ)^(2*u+1+2*k)+1) from constant_relation u k,du] at eq
  have cast := congrArg (Int.castRingHom (ZMod (modulus q))) eq
  have limit : (4:ZMod (modulus q))^(u+k)=(4:ZMod (modulus q))^((u+k)%30) := by
    calc
      _ = (4:ZMod (modulus q))^((u+k)%30+30*((u+k)/30)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,period_thirty,one_pow,mul_one]
  have exactRes : 27*(disc u k:ZMod (modulus q))=scaledResidue q (4^(residue (u+k)).val) := by
    dsimp [scaledResidue,residue]
    simp only [map_mul,map_add,map_sub,map_pow,_root_.map_ofNat,Int.coe_castRingHom] at cast
    rw [←limit]
    linear_combination cast
  rw [exactRes,phase_table]

theorem pair_nonsquare (u i j : ℕ) (sep : i%15≠j%15) : ¬IsSquare (disc u i*disc u j) := by
  have diff : (residue (u+i)).val%15≠(residue (u+j)).val%15 := by dsimp [residue];omega
  obtain ⟨q,opp⟩ := phase_separation _ _ diff
  let p := modulus q
  let : Fact p.Prime := ⟨moduli_prime q⟩
  rintro ⟨z,hz⟩
  let v : ZMod p := 27*(z:ZMod p)
  have e : (27*(disc u i:ZMod p))*(27*(disc u j:ZMod p))=v^2 := by
    have h := congrArg (Int.castRingHom (ZMod p)) hz
    simp only [map_mul,Int.coe_castRingHom] at h
    dsimp [v];linear_combination 27^2*h
  rw [←phase_actual q u i,←phase_actual q u j,←mul_pow,e,←pow_mul,(modulus_parity q).1] at opp
  by_cases zero : v=0
  · have pos : 0<p-1 := by have := (modulus_parity q).2;dsimp [p];omega
    rw [zero,zero_pow pos.ne'] at opp
    exact (different_units q).2 opp.symm
  · rw [ZMod.pow_card_sub_one_eq_one zero] at opp
    exact (different_units q).1 opp.symm

#print axioms phase_separation
#print axioms pair_nonsquare
end
end CunninghamChain.JonesQuarticBanks
