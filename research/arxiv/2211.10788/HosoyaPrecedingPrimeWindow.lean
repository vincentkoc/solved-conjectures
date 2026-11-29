import HosoyaIndependentAffinePrimeValues

/-! The complete window of preceding translates has a finite test using only the Hosoya term. -/
namespace Arxiv.«2211.10788».SignedPrimeGcd
open Finset SignedPrimeTails IndexDivisors CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

def preceding (N : ℕ) := (range N).image fun i : ℕ => -(i:ℤ)

private theorem window_size (b d : ℕ) {N : ℕ} (np : 0<N) :
    (signedShifts (affineTests b d (preceding N))).card ≤ N := by
  have zero : (0:ℤ)∈preceding N := mem_image.mpr ⟨0,mem_range.mpr np,by simp⟩
  have eq : (affineTests b d (preceding N)).image Test.c=preceding N := by
    simp [affineTests,Finset.image_image,Function.comp_def]
  rw [signedShifts,eq,insert_eq_of_mem zero]
  exact card_image_le.trans_eq (card_range N)

theorem window_local_iff (b d a N : ℕ) :
    localHit (affineTests b d (preceding N)) N.factorial a ↔
      N.factorial.Coprime (lucasFibonacciSum (b+d*a)) := by
  constructor
  · intro h
    by_contra bad
    obtain ⟨q,pr,dv⟩ := Nat.exists_prime_and_dvd (show N.factorial.gcd (lucasFibonacciSum (b+d*a))≠1 from bad)
    obtain ⟨qa,qu⟩ := Nat.dvd_gcd_iff.mp dv
    have le := pr.dvd_factorial.mp qa
    let i := a%q
    have it : i<N := (Nat.mod_lt _ pr.pos).trans_le le
    have hit := h ⟨-(i:ℤ),b,d,1⟩ (mem_image_of_mem _ (mem_image_of_mem (fun j : ℕ => -(j:ℤ)) (mem_range.mpr it)))
    have abs : ((a:ℤ)+(-(i:ℤ))).natAbs=a-i := by have := Nat.mod_le a q;dsimp [i];omega
    have left : q∣a-i := Nat.dvd_sub_mod a
    change N.factorial.gcd (((a:ℤ)+(-(i:ℤ))).natAbs.gcd (lucasFibonacciSum (b+d*a)))=1 at hit
    rw [abs] at hit
    exact pr.not_dvd_one (hit ▸ Nat.dvd_gcd qa (Nat.dvd_gcd left qu))
  · intro h t ht
    obtain ⟨c,_,rfl⟩ := mem_image.mp ht
    exact (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right ..) h)

theorem preceding_window_density (bv : BombieriVinogradov) (b h : ℕ) {d : ℕ} (dp : 0<d) :
    let N := 2*(h+2)
    let F := affineTests b d (preceding N)
    let pass := ∃ a<N.factorial,a.Coprime N.factorial ∧ N.factorial.Coprime (lucasFibonacciSum (b+d*a))
    (0 < mass F ↔ pass) ∧ ((witnesses F).Infinite ↔ pass) := by
  let N := 2*(h+2)
  let F := affineTests b d (preceding N)
  have ok := affine_good b dp (preceding N)
  have size := window_size b d (N:=N) (by dsimp [N];omega)
  have cov (q : ℕ) (pr : q.Prime) (small : q ≤ (signedShifts F).card) : q∣N.factorial :=
    Nat.dvd_factorial pr.pos (small.trans size)
  have pad (t : Test) (ht : t∈F) : t.k^2∣N.factorial := by
    obtain ⟨c,_,rfl⟩ := mem_image.mp ht
    exact (by simp : 1^2∣N.factorial)
  have s := joint_support_iff bv F ok (Nat.factorial_pos N) (even_factorial_dvd_fib h) cov pad
  have e : (localUnits F N.factorial).Nonempty ↔
      ∃ a<N.factorial,a.Coprime N.factorial ∧ N.factorial.Coprime (lucasFibonacciSum (b+d*a)) := by
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨u,v⟩ := mem_filter.mp ha
      obtain ⟨lt,au⟩ := mem_filter.mp u
      exact ⟨a,mem_range.mp lt,au,(window_local_iff b d a N).mp v⟩
    · rintro ⟨a,lt,au,v⟩
      exact ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr lt,au⟩,(window_local_iff b d a N).mpr v⟩⟩
  exact ⟨s.1.trans e,s.2.trans e⟩

#print axioms window_local_iff
#print axioms preceding_window_density
end
end Arxiv.«2211.10788».SignedPrimeGcd
