import CunninghamJonesLucasOrderSieve

/-! A finite Lucas-divisor and multiplicative-order certificate through degree 34. -/
namespace CunninghamChain.JonesLucasCoefficients
open Arxiv.«2211.10788».ProgressionClosure (lucas)

private def blocked (j u : ℕ) : Prop :=
  ∃ p ∈ (u+1).primeFactors, ¬p ∣ j ∧ ∀ q ∈ j.primeFactors, 2<q ∧
    ∃ k ∈ Finset.range q, p^k%q=q-1

private instance (j u : ℕ) : Decidable (blocked j u) := by unfold blocked; infer_instance

private theorem block_sound {j u : ℕ} (hj : 0<j) (h : blocked j u)
    (nec : ∀ p : ℕ, p.Prime → p ∣ u+1 → ¬p ∣ j →
      ∃ q : ℕ, q.Prime ∧ q ∣ j ∧ ¬2 ∣ orderOf (p : ZMod q)) : False := by
  obtain ⟨p,hp,no,all⟩ := h
  obtain ⟨pp,pv,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨q,qp,qj,odd⟩ := nec p pp pv no
  obtain ⟨hq,k,_,eq⟩ := all q (qp.mem_primeFactors qj hj.ne')
  let : Fact q.Prime := ⟨qp⟩
  have neg : (p:ZMod q)^k= -1 := by
    have modEq : p^k ≡ q-1 [MOD q] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : q-1<q)]; exact eq
    have cast := (ZMod.natCast_eq_natCast_iff ..).mpr modEq
    simpa only [Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ q),ZMod.natCast_self,
      Nat.cast_one,zero_sub] using cast
  have div := orderOf_pow_dvd (x:=(p:ZMod q)) k
  rw [neg,orderOf_neg_one,ringChar.eq (ZMod q) q,if_neg (by omega : q≠2)] at div
  exact odd div

private def row (j d : ℕ) : Prop := ∀ i : Fin (d.sqrt+1),
  1 < i.val → (i.val*(i.val+1)-1) ∣ d → i.val=2 ∨ blocked j i.val

private instance (j d : ℕ) : Decidable (row j d) := by unfold row; infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 10000000 in
private theorem rows (k : Fin 17) : row (2*k.val+1) (lucas (2*k.val+2)-2) := by
  fin_cases k <;> decide +kernel

/-- In degrees below 35 the Lucas bound and the parity test leave only the
coefficient six. -/
theorem six_of_small_reducible {m j : ℕ} (hm : 3 ≤ m) (hj : 0<j) (bound : j<35)
    (cop : j.Coprime m.totient)
    (red : ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))) : m=6 := by
  obtain ⟨u,hu,prod,nec⟩ := necessary_orders hm hj cop red
  have dv := coefficient_dvd_lucas hm hj cop red
  rw [prod] at dv
  have odd := (cop.coprime_dvd_right (even_iff_two_dvd.mp (Nat.totient_even hm))).odd_of_right
  obtain ⟨k,eq⟩ := odd
  let d := lucas (j+1)-2
  have sq : u ≤ d.sqrt := by
    apply Nat.le_sqrt.mpr
    have positive := lucas_ge_three (j-1)
    rw [show j-1+2=j+1 by omega] at positive
    have le := Nat.le_of_dvd (by omega : 0 < lucas (j+1)-2) dv
    rw [Nat.mul_add,Nat.mul_one] at le
    dsimp [d]; omega
  let i : Fin (d.sqrt+1) := ⟨u,by omega⟩
  have pass : row j d := by
    have h := rows (⟨k,by omega⟩ : Fin 17)
    simpa only [d,eq,Nat.add_assoc] using h
  rcases pass i hu dv with h|h
  · change u=2 at h
    rw [prod,h]
  · exact (block_sound hj h nec).elim

#print axioms six_of_small_reducible
end CunninghamChain.JonesLucasCoefficients
