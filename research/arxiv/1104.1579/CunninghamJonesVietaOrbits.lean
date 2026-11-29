import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq

/-! The positive Vieta orbits used by the Jones factor-constant test.
The descent is the one in Theorem 4 of Chan, Choi and Lam. -/
namespace CunninghamChain.JonesVieta

/-- Consecutive terms on the conic with parameter k, starting at (1,k). -/
def orbit (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,k)
  | n+1 => let p := orbit k n; (p.2,k*p.2-p.1)

/-- Every ordered positive solution of u²+v²=kuv+1 descends to (1,k). -/
theorem orbit_of_conic {k u v : ℕ} (hu : 0<u) (hv : u≤v) (eq : u^2+v^2=k*u*v+1) :
    ∃ r, orbit k r=(u,v) := by
  induction u using Nat.strong_induction_on generalizing v with
  | h u ih =>
    by_cases one : u=1
    · subst u
      have H : v*v=k*v := by nlinarith
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0<v) H
      exact ⟨0,by simp [orbit,this]⟩
    have above : v≤k*u := by
      by_contra! small
      have le := Nat.mul_le_mul_right v (show k*u+1≤v by omega)
      nlinarith only [eq,le,show 1<v by omega]
    let w := k*u-v
    have sum : w+v=k*u := Nat.sub_add_cancel above
    have prod : w*v+1=u^2 := by nlinarith only [congrArg (fun a : ℕ => a*v) sum,eq]
    have wpos : 0<w := by
      by_contra! z
      have : w=0 := by omega
      rw [this,zero_mul] at prod
      nlinarith [show 2≤u by omega]
    have wlt : w<u := by
      by_contra! le
      nlinarith only [Nat.mul_le_mul le hv,prod]
    have eq' : w^2+u^2=k*w*u+1 := by
      nlinarith only [congrArg (fun a : ℕ => a*w) sum,prod]
    obtain ⟨r,hr⟩ := ih w wlt wpos wlt.le eq'
    exact ⟨r+1,by simp [orbit,hr,show k*u-w=v by omega]⟩

theorem conic_of_congruences {u v : ℕ} (hu : 1<u) (hv : u≤v)
    (a : u^2 ≡ 1 [MOD v]) (b : v^2 ≡ 1 [MOD u]) :
    ∃ k, 2≤k ∧ u^2+v^2=k*u*v+1 := by
  have cup : (u^2).Coprime v := by simpa [Nat.Coprime] using a.gcd_eq
  have cop : u.Coprime v := cup.coprime_dvd_left (dvd_pow_self u (by decide : 2≠0))
  have u0 : u^2 ≡ 0 [MOD u] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self u (by decide : 2≠0))
  have v0 : v^2 ≡ 0 [MOD v] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self v (by decide : 2≠0))
  have du : u^2+v^2 ≡ 1 [MOD u] := by simpa using u0.add b
  have dv : u^2+v^2 ≡ 1 [MOD v] := by simpa using a.add v0
  have hp : 1 ≤ u^2+v^2 := by nlinarith only [hu, hv, Nat.one_le_pow 2 u (by omega)]
  obtain ⟨k,hk⟩ := cop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' hp).mp du.symm)
    ((Nat.modEq_iff_dvd' hp).mp dv.symm)
  have eq : u^2+v^2=k*u*v+1 := by rw [mul_comm k u,mul_assoc,mul_comm k v,←mul_assoc]; omega
  refine ⟨k,?_,eq⟩
  by_contra! sm
  have le := Nat.mul_le_mul_right (u*v) (show k≤1 by omega)
  nlinarith only [eq,le,Nat.mul_le_mul_right v hv,Nat.one_lt_pow (by decide : 2≠0) hu]


/-- At parameter two the orbit is the sequence of consecutive integers. -/
theorem orbit_two (r : ℕ) : orbit 2 r=(r+1,r+2) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [orbit,ih]; omega

private theorem ordered {k : ℕ} (hk : 2≤k) (r : ℕ) :
    0<(orbit k r).1 ∧ (orbit k r).1 < (orbit k r).2 := by
  induction r with
  | zero => simpa [orbit] using (show 0<1 ∧ 1<k by omega)
  | succ r ih =>
    change 0<(orbit k r).2 ∧ (orbit k r).2 < k*(orbit k r).2-(orbit k r).1
    have h := Nat.mul_le_mul_right (orbit k r).2 hk
    omega

def product (k r : ℕ) := (orbit k r).1*(orbit k r).2

private theorem grows {k : ℕ} (hk : 3≤k) (r : ℕ) : 4*product k r≤product k (r+1) := by
  have h := ordered (by omega : 2≤k) r
  let u := (orbit k r).1
  let v := (orbit k r).2
  change 0<u ∧ u<v at h
  change 4*(u*v)≤v*(k*v-u)
  have low : 2*v ≤ k*v-u := by have h3 := Nat.mul_le_mul_right v hk; omega
  -- For r=0, and then at every successor, v is at least twice u.
  have sep : 2*u≤v := by
    cases r with
    | zero => change 2*1≤k; omega
    | succ r =>
      change 2*(orbit k r).2 ≤ k*(orbit k r).2-(orbit k r).1
      have old := ordered (by omega : 2≤k) r
      have h3 := Nat.mul_le_mul_right (orbit k r).2 hk
      omega
  nlinarith only [Nat.mul_le_mul sep low]

private theorem first_product {k : ℕ} (hk : 3≤k) : (k-1)^3≤product k 1 := by
  change (k-1)^3≤k*(k*k-1)
  have sq := Nat.mul_self_lt_mul_self (show k-1<k by omega)
  rw [show (k-1)^3=(k-1)*((k-1)*(k-1)) by ring]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Two forward steps multiply a product by at least eight. This gives a
cube-root bound for the parameter and the depth together. -/
theorem orbit_size {k : ℕ} (hk : 3≤k) (r : ℕ) :
    ((k-1)*2^(r/2))^3 ≤ product k (r+1) := by
  induction r using Nat.twoStepInduction with
  | zero => simpa using first_product hk
  | one =>
    have base := first_product hk
    have grow : 4*product k 1≤product k 2 := grows hk 1
    simpa using (show (k-1)^3≤product k 2 by omega)
  | more r h _ =>
    have step : 4*product k (r+1)≤product k (r+2) := grows hk (r+1)
    have step' := grows hk (r+2)
    rw [show (r+2)/2=r/2+1 by omega,pow_succ 2 (r/2),←mul_assoc,mul_pow]
    norm_num
    omega

theorem parameter_dvd_product {k : ℕ} (hk : 2≤k) (r : ℕ) : k∣product k r := by
  induction r with
  | zero => simp [product,orbit]
  | succ r ih =>
    let u := (orbit k r).1
    let v := (orbit k r).2
    change k∣u*v at ih
    change k∣v*(k*v-u)
    have ord := (ordered hk r).2.le
    have low : u≤k*v := ord.trans (Nat.le_mul_of_pos_left _ (by omega : 0<k))
    have eq : v*(k*v-u)+u*v=k*(v*v) := by
      have sum := Nat.sub_add_cancel low
      nlinarith only [congrArg (fun z : ℕ => z*v) sum]
    exact (Nat.dvd_add_iff_left ih).mpr (eq ▸ dvd_mul_right ..)

theorem orbit_conic {k : ℕ} (hk : 2≤k) (r : ℕ) :
    (orbit k r).1^2+(orbit k r).2^2=k*product k r+1 := by
  induction r with
  | zero => simp [product,orbit,pow_two,Nat.add_comm]
  | succ r ih =>
    let u := (orbit k r).1
    let v := (orbit k r).2
    let w := k*v-u
    change u^2+v^2=k*(u*v)+1 at ih
    change v^2+w^2=k*(v*w)+1
    have low : u≤k*v := (ordered hk r).2.le.trans (Nat.le_mul_of_pos_left _ (by omega : 0<k))
    have sum : w+u=k*v := Nat.sub_add_cancel low
    nlinarith only [ih,congrArg (fun z : ℕ => z*u) sum,congrArg (fun z : ℕ => z*w) sum]

theorem first_le_product {k : ℕ} (hk : 3≤k) (r : ℕ) :
    k*(k^2-1)≤product k (r+1) := by
  induction r with
  | zero => simp [product,orbit,pow_two]
  | succ r ih => have := grows hk (r+1); omega

#print axioms parameter_dvd_product
#print axioms orbit_conic
#print axioms first_le_product
#print axioms orbit_of_conic
#print axioms conic_of_congruences
#print axioms orbit_two
#print axioms orbit_size
end CunninghamChain.JonesVieta
