import CunninghamOffsetParity
import CunninghamOffsetCoverBound

/-! A finite formula for the shifted local exponent at every prime. -/
namespace CunninghamChain.ShiftedDivisor
open Finset
open scoped Classical

noncomputable def phaseIndex (q h : ℕ) : ℕ :=
  let js := (range (q-1)).filter fun j => (h:ZMod q)+2=2^j*2
  if H : js.Nonempty then js.min' H else 0

theorem phaseIndex_spec {q h : ℕ} (pr : q.Prime) (odd : 2<q)
    (full : orderOf (2:ZMod q)=q-1) (nz : (h:ZMod q)+2≠0) :
    phaseIndex q h<orderOf (2:ZMod q) ∧ (h:ZMod q)+2=2^(phaseIndex q h)*2 := by
  classical
  obtain ⟨j,hj,eq⟩ := primitive_phase pr odd full nz
  let js := (range (q-1)).filter fun i => (h:ZMod q)+2=2^i*2
  have mem : j∈js := mem_filter.mpr ⟨mem_range.mpr (full ▸ hj),eq⟩
  have ne : js.Nonempty := ⟨j,mem⟩
  have atmin : phaseIndex q h=js.min' ne := dif_pos ne
  rw [atmin,full]
  have spec := mem_filter.mp (js.min'_mem ne)
  exact ⟨mem_range.mp spec.1,spec.2⟩

noncomputable def localExponent (h k q : ℕ) : ℕ :=
  if k=0 then 0
  else if q=2 then if 2∣h then 0 else 1
  else if orderOf (2:ZMod q)≠q-1 ∨ (h:ZMod q)+2=0 then 0
  else if k<q-1 then if ∃ a : ZMod q, a≠0 ∧ survives h k a then 0 else 1
  else PairedFixedDivisor.exponent (phaseIndex q h+k) q

theorem offset_minimum (h k : ℕ) {q : ℕ} (pr : q.Prime) : minimumAt h k q (localExponent h k q) := by
  classical
  let : Fact q.Prime := ⟨pr⟩
  unfold localExponent
  split
  · rename_i eq
    subst k
    exact ⟨⟨1,by decide,by simp,by simp [paired,branch]⟩,fun _ _ => Nat.zero_le _⟩
  · rename_i kp
    split
    · rename_i eq
      subst q
      split
      · rename_i even
        apply centered_minimum Nat.prime_two
        rw [(ZMod.natCast_eq_zero_iff h 2).mpr even]
        decide
      · rename_i odd
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp
        exact two_minimum_odd odd j
    · rename_i ne
      have odd : 2<q := by have := pr.two_le;omega
      split
      · rename_i gap
        rcases gap with short|center
        · obtain ⟨a,unit,ok⟩ := nonprimitive_survivor pr odd short h
          exact zero_minimum pr unit (ok k)
        · exact centered_minimum pr center k
      · rename_i good
        push Not at good
        obtain ⟨jlt,phase⟩ := phaseIndex_spec pr odd good.1 good.2
        split
        · rename_i short
          exact short_minimum pr odd good.1 short jlt phase
        · rename_i long
          obtain ⟨⟨x,xp,unit,val⟩,lo⟩ := long_minimum pr odd good.1 jlt (by omega) phase (k:=k)
          have nd := (ZMod.natCast_eq_zero_iff x q).not.mp (unit ▸ one_ne_zero)
          exact ⟨⟨x,xp,(pr.coprime_iff_not_dvd.mpr nd).symm,val⟩,lo⟩

theorem outside_support {h k q : ℕ} (pr : q.Prime) (large : 2*k<q) : localExponent h k q=0 := by
  by_cases kp : k=0
  · simp [localExponent,kp]
  have odd : 2<q := by omega
  obtain ⟨a,nz,ok⟩ := large_survivor pr odd large h
  obtain ⟨x,xp,_,zero⟩ := realize_survivor pr nz ok
  exact Nat.eq_zero_of_le_zero (zero ▸ (offset_minimum h k pr).2 x xp)

#print axioms phaseIndex_spec
#print axioms offset_minimum
#print axioms outside_support
end CunninghamChain.ShiftedDivisor
