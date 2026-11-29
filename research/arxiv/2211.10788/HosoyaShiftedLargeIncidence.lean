import HosoyaShiftedCofactorSize

/-! Counting incidences above a large prime threshold by the complementary
factor of p+c. The offset may grow with the sample. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open Finset

def commonPrimes (c r d p : ℕ) := (p+c).primeFactors.filter fun q => q∣lucasFibonacciSum (r+d*(p+c))

theorem large_incidence (c r d x P T : ℕ) (five : 5≤P) (cover : x+c≤P*T) :
    (∑ p∈x.primesLE,((commonPrimes c r d p).filter (P<·)).card) ≤
      T*(2*(r+d*T)+9) := by
  classical
  let A (p : ℕ) := (commonPrimes c r d p).filter (P<·)
  let B (m : ℕ) := (obstruction r (d*m)).primeFactors
  let source := x.primesLE.sigma A
  let target := (Icc 1 T).sigma B
  let f (z : Σ _ : ℕ,ℕ) : Σ _ : ℕ,ℕ := ⟨(z.1+c)/z.2,z.2⟩
  have spec {p q : ℕ} (h : (⟨p,q⟩ : Σ _ : ℕ,ℕ)∈source) :
      p∈x.primesLE ∧ q.Prime ∧ q∣p+c ∧ P<q ∧ q∣lucasFibonacciSum (r+d*(p+c)) := by
    obtain ⟨hp,hq⟩ := mem_sigma.mp h
    obtain ⟨hc,gt⟩ := mem_filter.mp hq
    obtain ⟨hv,hu⟩ := mem_filter.mp hc
    obtain ⟨qp,dv,_⟩ := Nat.mem_primeFactors.mp hv
    exact ⟨hp,qp,dv,gt,hu⟩
  have sub : Set.MapsTo f (↑source) (↑target) := by
    rintro ⟨p,q⟩ mem
    obtain ⟨hp,qp,⟨m,hm⟩,gt,hit⟩ := spec mem
    have mp : 0 < m := Nat.pos_of_mul_pos_left (hm ▸ (Nat.mem_primesLE.mp hp).2.pos.trans_le (Nat.le_add_right ..))
    have mt : m≤T := by
      by_contra! lt
      have h := Nat.mul_lt_mul_of_pos_left lt qp.pos
      have h' := Nat.mul_le_mul_right T gt.le
      have px := (Nat.mem_primesLE.mp hp).1
      omega
    have obs := prime_mem_obstruction qp (by omega) r (d*m) (by
      simpa [hm,Nat.mul_left_comm] using hit)
    change (⟨(p+c)/q,q⟩ : Σ _ : ℕ,ℕ)∈target
    rw [hm,Nat.mul_div_cancel_left _ qp.pos]
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨mp,mt⟩,obs⟩
  have inj : Set.InjOn f (↑source) := by
    rintro ⟨p,q⟩ h₁ ⟨s,t⟩ h₂ eq
    obtain ⟨_,qp,dv,_,_⟩ := spec h₁
    obtain ⟨_,_,dt,_,_⟩ := spec h₂
    have et : q=t := congrArg (fun z : Σ _ : ℕ,ℕ => z.2) eq
    subst t
    have e : (p+c)/q=(s+c)/q := congrArg Sigma.fst eq
    have l := Nat.div_mul_cancel dv
    have u := Nat.div_mul_cancel dt
    rw [e,u] at l
    simp [show p=s by omega]
  have bound := card_le_card_of_injOn f sub inj
  change source.card≤target.card at bound
  rw [show source.card=∑ p∈x.primesLE,(A p).card by simp [source,card_sigma]] at bound
  apply bound.trans
  simp only [target,card_sigma]
  calc
    _ ≤ ∑ _m∈Icc 1 T, (2*(r+d*T)+9) := sum_le_sum fun m hm =>
      (obstruction_card r (d*m)).trans (by gcongr;exact (mem_Icc.mp hm).2)
    _ = _ := by simp

#print axioms large_incidence
end Arxiv.«2211.10788».ShiftedPrimeTails
