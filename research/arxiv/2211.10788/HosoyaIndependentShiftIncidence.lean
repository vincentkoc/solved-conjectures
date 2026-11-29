import HosoyaSignedCofactorSize

/-! Large prime divisors of a translated prime input and an independently indexed Hosoya term. -/
namespace Arxiv.«2211.10788».SignedPrimeTails
open Finset CongruenceClosure

def primeDivisors (c : ℤ) (b d p : ℕ) := ((p:ℤ)+c).toNat.primeFactors.filter fun q => q∣lucasFibonacciSum (b+d*p)

theorem large_incidence (c : ℤ) (b d x P T : ℕ) (five : 5≤P) (cover : x+c.natAbs≤P*T) :
    (∑ p∈x.primesLE,((primeDivisors c b d p).filter (P<·)).card) ≤
      T*(2*((b-(d:ℤ)*c).natAbs+d*T)+6) := by
  classical
  let A (p : ℕ) := (primeDivisors c b d p).filter (P<·)
  let z : ℤ := b-(d:ℤ)*c
  let B (m : ℕ) := (signedObstruction z (d*m)).primeFactors
  let source := x.primesLE.sigma A
  let target := (Icc 1 T).sigma B
  let f (z : Σ _ : ℕ,ℕ) : Σ _ : ℕ,ℕ := ⟨((z.1:ℤ)+c).toNat/z.2,z.2⟩
  have spec {p q : ℕ} (h : (⟨p,q⟩ : Σ _ : ℕ,ℕ)∈source) :
      p∈x.primesLE ∧ q.Prime ∧ q∣((p:ℤ)+c).toNat ∧ 0<(p:ℤ)+c ∧ P<q ∧ q∣lucasFibonacciSum (b+d*p) := by
    obtain ⟨hp,hq⟩ := mem_sigma.mp h
    obtain ⟨hc,gt⟩ := mem_filter.mp hq
    obtain ⟨hv,hu⟩ := mem_filter.mp hc
    obtain ⟨qp,dv,nz⟩ := Nat.mem_primeFactors.mp hv
    change ((p:ℤ)+c).toNat ≠ 0 at nz
    exact ⟨hp,qp,dv,by omega,gt,hu⟩
  have sub : Set.MapsTo f (↑source) (↑target) := by
    rintro ⟨p,q⟩ mem
    obtain ⟨hp,qp,⟨m,hm⟩,pos,gt,hit⟩ := spec mem
    have mp : 0 < m := by apply Nat.pos_of_mul_pos_left (a:=q);omega
    have mt : m≤T := by
      by_contra! lt
      have h := Nat.mul_lt_mul_of_pos_left lt qp.pos
      have h' := Nat.mul_le_mul_right T gt.le
      have px := (Nat.mem_primesLE.mp hp).1
      omega
    have input : (p:ℤ)+c=q*m := by exact_mod_cast (Int.toNat_of_nonneg pos.le).symm.trans (congrArg (fun a : ℕ => (a:ℤ)) hm)
    have index : z+((q*(d*m):ℕ):ℤ)=((b+d*p:ℕ):ℤ) := by
      dsimp [z];linear_combination (d:ℤ)*input.symm
    have obs := signed_prime_mem qp (by omega) z (d*m) (by rw [index,signed_nat];exact_mod_cast hit)
    change (⟨((p:ℤ)+c).toNat/q,q⟩ : Σ _ : ℕ,ℕ)∈target
    rw [hm,Nat.mul_div_cancel_left _ qp.pos]
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨mp,mt⟩,obs⟩
  have inj : Set.InjOn f (↑source) := by
    rintro ⟨p,q⟩ h₁ ⟨s,t⟩ h₂ eq
    obtain ⟨_,qp,dv,pos,_,_⟩ := spec h₁
    obtain ⟨_,_,dt,posS,_,_⟩ := spec h₂
    have et : q=t := congrArg (fun z : Σ _ : ℕ,ℕ => z.2) eq
    subst t
    have e : ((p:ℤ)+c).toNat/q=((s:ℤ)+c).toNat/q := congrArg Sigma.fst eq
    have l := Nat.div_mul_cancel dv
    have u := Nat.div_mul_cancel dt
    rw [e,u] at l
    have eqNat : ((s:ℤ)+c).toNat=((p:ℤ)+c).toNat := l
    simp [show p=s by omega]
  have bound := card_le_card_of_injOn f sub inj
  change source.card≤target.card at bound
  rw [show source.card=∑ p∈x.primesLE,(A p).card by simp [source,card_sigma]] at bound
  apply bound.trans
  simp only [target,card_sigma]
  calc
    _ ≤ ∑ _m∈Icc 1 T, (2*((b-(d:ℤ)*c).natAbs+d*T)+6) := sum_le_sum fun m hm =>
      (signed_obstruction_card z (d*m)).trans (by gcongr;exact (mem_Icc.mp hm).2)
    _ = _ := by simp

#print axioms large_incidence
end Arxiv.«2211.10788».SignedPrimeTails
