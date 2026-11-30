import CunninghamJonesSplitWitness

/-! A single regular parameter row is covered by two order tests. -/
namespace CunninghamChain.JonesOrderGrid
open Finset Polynomial
open scoped Classical
noncomputable section

def regularRow (m X : ℕ) := X.primesLE.filter fun q =>
  q ∉ ramified m ∧ ∃ n : ℕ, ¬Irreducible ((jonesSumPolynomial m (q^n)).map (Int.castRingHom ℚ))

theorem weight_mono {s t : Finset ℕ} (h : s ⊆ t) : primeWeight s ≤ primeWeight t :=
  sum_le_sum_of_subset h

theorem regular_row_weight {m L X R S H : ℕ} (six : 6 ≤ m) (size : m ≤ 2^L) (parity : m%4=2)
    (cut : X ≤ (R+1)*(S+1)*H) :
    primeWeight (regularRow m X) ≤ 2*L*H^2+(R+1)*(S+1)*(4*(R+L*S)) := by
  have np : 0 < m := by omega
  have data {q : ℕ} (h : q ∈ regularRow m X) : q.Prime ∧ q ≤ X ∧ ¬q∣m ∧ ¬q∣m.totient := by
    obtain ⟨h',reg,_⟩ := mem_filter.mp h
    have pr := Nat.prime_of_mem_primesLE h'
    exact ⟨pr,(Nat.mem_primesLE.mp h').1,
      fun dv => reg (mem_union_left _ (Nat.mem_primeFactors.mpr ⟨pr,dv,np.ne'⟩)),
      fun dv => reg (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨pr,dv,(Nat.totient_pos.mpr np).ne'⟩))⟩
  by_cases ne : (regularRow m X).Nonempty
  · obtain ⟨q,hq⟩ := ne
    obtain ⟨pr,_,reg,tot⟩ := data hq
    obtain ⟨_,_,n,red⟩ := mem_filter.mp hq
    have big : 6 < m := by
      by_contra! small
      have eq : m=6 := by omega
      rw [eq] at red reg
      exact reg ((six_base pr red) ▸ (by decide : 3∣6))
    obtain ⟨u,hu,shape⟩ := JonesRoughDegrees.consecutive_of_reducible (by omega)
      (pow_pos pr.pos n) ((pr.coprime_iff_not_dvd.mpr tot).pow_left n) red
    obtain ⟨a,am,b,bm,h⟩ := consecutive_witness shape hu big parity R S H
    have sub : regularRow m X ⊆ oneFactors b H ∪ rectangleFactors 2 a R S := by
      intro q hq
      obtain ⟨pr,qx,reg,tot⟩ := data hq
      let _ : Fact q.Prime := ⟨pr⟩
      obtain ⟨_,_,n,red⟩ := mem_filter.mp hq
      by_contra clear
      exact red (h reg tot clear (qx.trans cut) n)
    exact (weight_mono sub).trans ((weight_union ..).trans
      (Nat.add_le_add (one_weight (bm.trans size) H) (rectangle_weight (am.trans size) R S)))
  · simp [not_nonempty_iff_eq_empty.mp ne,primeWeight]

#print axioms regular_row_weight
end
end CunninghamChain.JonesOrderGrid
