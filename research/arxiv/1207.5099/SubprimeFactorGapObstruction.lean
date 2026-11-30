import SubprimeRoughFactor

/-! # An obstruction in the total number of prime factors of the multiplier -/

namespace Arxiv.«1207.5099».RayFixedPoints

/-- Some remaining prime factor is at least the threshold times the preceding product. -/
def AdmitsSplit (T g : ℕ) : Prop :=
  ∃ b h : ℕ, 0<b ∧ 1<h ∧ g=b*h ∧ T*b ≤ h.minFac

private theorem suffix_bound (k : ℕ) {T g b z : ℕ} (hb : 0<b) (hz : 0<z)
    (whole : g=b*z) (length : z.primeFactorsList.length=k) (bad : ¬AdmitsSplit T g) :
    T*g ≤ (T*b)^(2^k) := by
  induction k generalizing b z with
  | zero =>
    have empty : z.primeFactorsList=[] := List.length_eq_zero_iff.mp length
    have one : z=1 := by rcases (Nat.primeFactorsList_eq_nil _).mp empty with h|h <;> omega
    simp [whole,one]
  | succ k ih =>
    have two : 1<z := by
      by_contra! h
      have one : z=1 := by omega
      simp [one] at length
    let p := z.minFac
    let v := z/p
    have prime : p.Prime := Nat.minFac_prime (by omega)
    have prod : p*v=z := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have vp : 0<v := Nat.div_pos (Nat.minFac_le hz) prime.pos
    have next : g=(b*p)*v := by rw [Nat.mul_assoc,prod,whole]
    have peel : z.primeFactorsList=p::v.primeFactorsList := by
      obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤z by omega)
      simpa [p,v,Nat.add_comm] using Nat.primeFactorsList_add_two n
    rw [peel,List.length_cons] at length
    have small : p≤T*b := by
      by_contra! gt
      exact bad ⟨b,z,hb,two,whole,gt.le⟩
    have h := ih (Nat.mul_pos hb prime.pos) vp next (by omega)
    calc
      T*g ≤ (T*(b*p))^(2^k) := h
      _ ≤ ((T*b)^2)^(2^k) := Nat.pow_le_pow_left (by
        rw [sq,←Nat.mul_assoc]; exact Nat.mul_le_mul_left _ small) _
      _ = (T*b)^(2^(k+1)) := by rw [←pow_mul,pow_succ' 2 k]

theorem obstruction {T g : ℕ} (hg : 0<g) (bad : ¬AdmitsSplit T g) :
    T*g ≤ T^(2^g.primeFactorsList.length) := by
  simpa using suffix_bound g.primeFactorsList.length (b:=1) (z:=g)
    (by decide) hg (by simp) rfl bad

theorem all_rays_of_split {M g : ℕ} (good : AdmitsSplit (2*M) g)
    {x y : ℕ} (hx : 0<x) (hy : 0<y) (bound : max x y ≤ M) :
    ∃ k t : ℕ, 1<t ∧ (step^[k]) (g*x,g*y)=(t,t) ∧ Function.IsFixedPt step (t,t) := by
  obtain ⟨b,h,hb,hh,rfl,gap⟩ := good
  have b' : 2*(b*max x y) ≤ (2*M)*b := by
    rw [Nat.mul_comm b (max x y),←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bound)
  obtain ⟨k,t,_,ht,same,fix⟩ := fixed_of_split hb hh hx hy (b'.trans gap)
  exact ⟨k,t,ht,same,fix⟩

end Arxiv.«1207.5099».RayFixedPoints

#print axioms Arxiv.«1207.5099».RayFixedPoints.obstruction
#print axioms Arxiv.«1207.5099».RayFixedPoints.all_rays_of_split
