import Green51MixedHammingWitness

/-! # A rounded address allocation in every ambient dimension -/

open scoped Pointwise

open Finset Real Green50Downsets Green51PopularLayers Green53ParityThreshold Module
open scoped Classical
namespace Green51MixedHamming

def address_width (n : ℕ) := 2*(Nat.log 2 n+1)+n%2

theorem width_fit {n : ℕ} (big : 64≤n) : address_width n+2≤n := by
  let d := Nat.log 2 n
  have hd : 6≤d := (Nat.le_log_iff_pow_le (by decide) (by omega : n≠0)).2 (by norm_num;omega)
  have aux (j : ℕ) (hj : 6≤j) : 2*j+5≤2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have h := Nat.pow_log_le_self 2 (by omega : n≠0)
  have v := aux d hd
  change 2*(d+1)+n%2+2≤n
  exact le_trans (by omega : _≤2^d) h

theorem capacity_square {n : ℕ} (hn : 0<n) : n*n≤2^(address_width n) := by
  let d := Nat.log 2 n+1
  have hi : n≤2^d := (Nat.lt_pow_succ_log_self (by decide) n).le
  calc
    _ ≤ (2^d)*(2^d) := Nat.mul_le_mul hi hi
    _ = 2^(2*d) := by rw [two_mul, pow_add 2 d d]
    _ ≤ 2^(address_width n) := Nat.pow_le_pow_right (by decide) (by dsimp [address_width,d];omega)

theorem allocation_error {n m s : ℕ} (dim : n=m+s) (hn : 0<n) (square : n*n≤2^s) :
    let K := 2^s/n
    let l := 2^s-m*K
    2^s=m*K+l ∧ n*K≤2^s ∧ n*l≤(s+1)*2^s := by
  let Q := 2^s
  let K := Q/n
  have cap : n*K≤Q := Nat.mul_div_le Q n
  have sub : m*K≤Q := (Nat.mul_le_mul_right K (by omega : m≤n)).trans cap
  have rem := Nat.mod_add_div Q n
  have lt := Nat.mod_lt Q hn
  change Q=m*K+(Q-m*K) ∧ n*K≤Q ∧ n*(Q-m*K)≤_
  have gap := Nat.sub_add_cancel sub
  refine ⟨by omega,cap,?_⟩
  have e : Q-m*K=Q%n+s*K := by
    change Q%n+n*K=Q at rem
    have de : n*K=m*K+s*K := congrArg (fun a : ℕ => a*K) dim |>.trans (Nat.add_mul m s K)
    rw [de] at rem
    omega
  rw [e,mul_add]
  have err : n*(Q%n)≤Q := (Nat.mul_le_mul_left n lt.le).trans square
  change n*(Q%n)+n*(s*K)≤(s+1)*Q
  nlinarith only [err,Nat.mul_le_mul_left s cap]

theorem all_dimensions {n : ℕ} (big : 64≤n) :
    ∃ (A : Finset (Cube n)) (m l : ℕ), n=m+address_width n ∧ n*l≤(address_width n+1)*2^(address_width n) ∧
      2*A.card+l*m.choose (m/2)=2^n ∧ ∀ H : Submodule F (Cube n), n≤finrank F H+1 →
        ∃ z∈H, 2*n*(representatives A z).card≤2^n := by
  let s := address_width n
  let m := n-s
  have fit := width_fit big
  have dim : n=m+s := by dsimp [m,s];omega
  have shape : m=2*(m/2-1)+2 := by dsimp [m,s,address_width] at *;omega
  obtain ⟨eq,cap,loss⟩ := allocation_error dim (by omega) (capacity_square (by omega))
  obtain ⟨A,size,fail⟩ := finite_obstruction dim eq shape cap
  exact ⟨A,m,_,dim,loss,size,fail⟩

end Green51MixedHamming

#print axioms Green51MixedHamming.address_width
#print axioms Green51MixedHamming.width_fit
#print axioms Green51MixedHamming.capacity_square
#print axioms Green51MixedHamming.allocation_error
#print axioms Green51MixedHamming.all_dimensions
