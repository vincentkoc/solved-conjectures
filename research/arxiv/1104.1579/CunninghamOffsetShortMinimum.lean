import CunninghamOffsetAvoidance

/-! The finite residue test determines the least valuation before the first full period. -/
namespace CunninghamChain.ShiftedDivisor
open Finset PairedFixedDivisor

def minimumAt (h k q v : ℕ) : Prop :=
  (∃ x : ℕ, 0<x ∧ x.Coprime q ∧ (paired h k x).factorization q=v) ∧
    ∀ x>0,v≤(paired h k x).factorization q

theorem zero_minimum {q h k : ℕ} (pr : q.Prime) {a : ZMod q} (nz : a≠0)
    (ok : survives h k a) : minimumAt h k q 0 :=
  ⟨realize_survivor pr nz ok,fun _ _ => Nat.zero_le _⟩

theorem centered_minimum {q h : ℕ} (pr : q.Prime) (center : (h:ZMod q)+2=0) (k : ℕ) :
    minimumAt h k q 0 := by
  let : Fact q.Prime := ⟨pr⟩
  apply zero_minimum pr (a:=1) one_ne_zero
  intro i _
  have eq : (1:ZMod q)+h+1=0 := by linear_combination center
  simp [eq]

theorem short_exponent {q k j : ℕ} (small : k<q-1) (shift : j<q-1) :
    exponent (j+k) q≤1 := by
  have dp : 0<q-1 := by omega
  have count : (j+k)/(q-1)<2 := (Nat.div_lt_iff_lt_mul dp).mpr (by omega)
  let t := (j+k)/(q-1)
  have le : t≤1 := by dsimp [t];omega
  unfold exponent
  split
  · decide
  · change (if _ then t else t+t.factorial.factorization q)≤1
    interval_cases t <;> simp

open scoped Classical in
theorem short_minimum {q j k h : ℕ} (pr : q.Prime) (odd : 2<q)
    (full : orderOf (2:ZMod q)=q-1) (small : k<q-1) (shift : j<orderOf (2:ZMod q))
    (phase : (h:ZMod q)+2=2^j*2) :
    minimumAt h k q (if ∃ a : ZMod q, a≠0 ∧ survives h k a then 0 else 1) := by
  classical
  let : Fact q.Prime := ⟨pr⟩
  split
  · rename_i yes
    obtain ⟨a,nz,ok⟩ := yes
    exact zero_minimum pr nz ok
  · rename_i no
    have pos : 0<k := by
      by_contra! z
      exact no ⟨1,one_ne_zero,fun i hi => by omega⟩
    have lower (x : ℕ) (xp : 0<x) : 1≤(paired h k x).factorization q := by
      have dv : q∣paired h k x := by
        by_contra nd
        have ok := (survives_iff pr xp h k).mpr nd
        exact no ⟨_,survives_unit pos ok,ok⟩
      simpa using (pr.pow_dvd_iff_le_factorization (paired_pos h k xp).ne' (k:=1)).mp
        (by simpa using dv)
    obtain ⟨x,xp,eq,hx⟩ := shifted_minimizer pr odd full shift k h phase
    have nd := (ZMod.natCast_eq_zero_iff x q).not.mp (eq ▸ one_ne_zero)
    have le := short_exponent small (full ▸ shift)
    exact ⟨⟨x,xp,(pr.coprime_iff_not_dvd.mpr nd).symm,by have := lower x xp;omega⟩,lower⟩

#print axioms centered_minimum
#print axioms short_minimum
end CunninghamChain.ShiftedDivisor
