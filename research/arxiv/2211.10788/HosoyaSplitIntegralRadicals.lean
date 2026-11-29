import HosoyaRadicalTorusIdentification

/-! Integral monic polynomials for the split Lagarias radicals at arbitrary levels. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Polynomial HosoyaRadicalClasses QuinticTests
noncomputable section

def scale (b : Bool) : ℕ := if b then 11 else 1

/-- Multiply the radical itself by eleven on the target side to clear its
denominator without changing its splitting field over the golden phase. -/
def toric (R : Type*) [CommRing R] (n : ℕ) (b : Bool) : R[X] :=
  if b then (X^n)^2-C (27*11^(n-1))*X^n+C (11^(2*n))
  else (X^n)^2+C 3*X^n+1

theorem toric_map {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (n : ℕ) (b : Bool) :
    (toric K n b).map f=toric L n b := by
  cases b <;> simp [toric, Polynomial.map_ofNat,_root_.map_ofNat]

theorem toric_degree (K : Type*) [CommRing K] [Nontrivial K] {n : ℕ} (hn : 0<n) (b : Bool) :
    (toric K n b).IsMonicOfDegree (2*n) := by
  have h := (isMonicOfDegree_X_pow K n).pow 2
  have small (t : K) : (C t*X^n).natDegree<n*2 :=
    (natDegree_C_mul_le t (X^n : K[X])).trans_lt (by rw [natDegree_X_pow]; omega)
  have pos : 0<n*2 := by omega
  rw [Nat.mul_comm 2 n]
  cases b
  · exact (h.add_right (small _)).add_right (by simpa using pos)
  · simp only [toric,if_true,sub_eq_add_neg]
    exact (h.add_right (by simpa only [natDegree_neg] using small (27*11^(n-1)))).add_right (by simpa only [natDegree_C] using pos)

theorem toric_factors {K : Type*} [Field K] (two : (2:K)≠0) (eleven : (11:K)≠0)
    {s : K} (hs : s^2=5) {n : ℕ} (hn : 0<n) (b : Bool) :
    toric K n b=(X^n-C ((scale b:K)^n*torusValue s b))*
      (X^n-C ((scale b:K)^n*torusValue (-s) b)) := by
  have h22 : (22:K)≠0 := by simpa only [show (22:K)=2*11 by norm_num] using mul_ne_zero two eleven
  have pair (t : Bool) : torusValue s t+torusValue (-s) t=level t ∧
      torusValue s t*torusValue (-s) t=1 := by
    cases t <;> simp only [torusValue,level,Bool.false_eq_true,if_false,if_true] <;>
      constructor <;> field_simp <;> ring_nf <;> rw [hs] <;> norm_num
  let u := torusValue s b
  let v := torusValue (-s) b
  let D : K := scale b
  have factor : (X^n-C (D^n*u))*(X^n-C (D^n*v)) =
      (X^n)^2-C (D^n*(u+v))*X^n+C ((D^n)^2*(u*v)) := by
    simp only [mul_add,map_add,map_mul,map_pow]; ring
  change _=(X^n-C (D^n*u))*(X^n-C (D^n*v))
  rw [factor]
  dsimp only [u,v]
  rw [(pair b).1,(pair b).2,mul_one]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases b
  · simp [toric,D,scale,level]
  · have eq : (11:K)^(t+1)*(27/11)=27*11^t := by rw [pow_succ]; field_simp
    simp [toric,D,scale,level,eq,←pow_mul,show 2*(t+1)=(t+1)*2 by omega]

#print axioms toric_map
#print axioms toric_degree
#print axioms toric_factors
end
end Arxiv.«2211.10788».HosoyaSplitDensity
