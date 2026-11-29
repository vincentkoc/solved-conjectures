import Green33CoprimePrimeQuotients
import Green33CompatibleQuotientMask

/-! Single and paired prime-divisor masks for the full finite abelian
witness predicate. In a product quotient the same sign pattern supplies
both congruences and all populations. -/
namespace Green33PolynomialRigidity
open Finset Green33CoreSpectrum Green33AbelianDefect
open scoped Classical
variable (K:Type) [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem witness_masks (half:∀ z:K,∃ u,u+u=z) (non:1<Fintype.card K) (H:ℕ) :
    ∃ L:ℕ,∀ k q,L≤k → witness H k q →
      (∀ (G:Type) [AddCommGroup G] [Fintype G],Fintype.card G=q → ∃ π:G→+K,Function.Surjective π) →
        ∃ S,compatible K half H k S := by
  obtain ⟨L,law⟩:=quotient_compatible K half non H
  refine ⟨L,fun k q late ⟨G,g,f,d,A,full,size,order,budget⟩ quotient=>?_⟩
  obtain ⟨π,onto⟩:=quotient G order
  rw [←size];apply law G A π onto (size ▸ late) full
  rwa [size,order]

theorem prime_masks {p:ℕ} (pp:p.Prime) (odd:Odd p) (H:ℕ) :
    let pn:ℕ+:=⟨p,pp.pos⟩
    ∃ L:ℕ,∀ k,L≤k → occursAt H p k → ∃ S,compatible (ZMod pn) (cyclic_half pn odd) H k S := by
  let pn:ℕ+:=⟨p,pp.pos⟩
  obtain ⟨L,law⟩:=witness_masks (ZMod pn) (cyclic_half pn odd) (by rw [ZMod.card];exact pp.one_lt) H
  refine ⟨L,fun k late ⟨q,w,dv⟩=>law k q late w (fun G _ _ order=>prime_quotient G pp (order ▸ dv))⟩

theorem pair_half {P L:Type*} [Add P] [Add L] (hp:∀ z:P,∃ u,u+u=z) (hl:∀ z:L,∃ u,u+u=z)
    (z:P×L) : ∃ u,u+u=z := by
  obtain ⟨x,hx⟩:=hp z.1;obtain ⟨y,hy⟩:=hl z.2
  exact ⟨(x,y),Prod.ext hx hy⟩

theorem paired_masks {p l:ℕ} (pp:p.Prime) (lp:l.Prime) (po:Odd p) (lo:Odd l) (distinct:p≠l) (H:ℕ) :
    let pn:ℕ+:=⟨p,pp.pos⟩;let ln:ℕ+:=⟨l,lp.pos⟩
    let K:=ZMod pn × ZMod ln
    ∃ L:ℕ,∀ k q,L≤k → witness H k q → p∣q → l∣q →
      ∃ S,compatible K (pair_half (cyclic_half pn po) (cyclic_half ln lo)) H k S := by
  let pn:ℕ+:=⟨p,pp.pos⟩;let ln:ℕ+:=⟨l,lp.pos⟩
  let K:=ZMod pn × ZMod ln
  have non:1<Fintype.card K:=by
    dsimp [K];rw [Fintype.card_prod,ZMod.card,ZMod.card]
    exact (pp.one_lt.trans_le (Nat.le_mul_of_pos_right _ lp.pos))
  obtain ⟨L,law⟩:=witness_masks K (pair_half (cyclic_half pn po) (cyclic_half ln lo)) non H
  refine ⟨L,fun k q late w pd ld=>law k q late w ?_⟩
  intro G _ _ order
  exact two_prime_quotient G pp lp distinct (order ▸ pd) (order ▸ ld)

#print axioms witness_masks
#print axioms prime_masks
#print axioms paired_masks
end Green33PolynomialRigidity
