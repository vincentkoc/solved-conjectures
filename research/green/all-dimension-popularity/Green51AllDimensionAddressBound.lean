import Green51RoundedAddressInputs

/-! # A simultaneous upper bound for every codimension at each half-density input size -/

open scoped Pointwise

open Finset Green50Downsets Green53ParityThreshold Green51PopularLayers Module
open scoped Classical
namespace Green51UnevenAddresses

theorem slots_cap {m Q : ℕ} (hQ : 0 < Q) : m * slots Q m ≤ Q+m-1 := by
  have h := Nat.mul_div_le (Q-1) m
  dsimp [slots]
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem slots_cost {m Q : ℕ} (hm : 0 < m) (hQ : 0 < Q) (size : (m-1)^2≤Q) :
    (m-1)*slots Q m≤Q := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one] at size ⊢
  have h := slots_cap (m:=u+1) hQ
  have eq : Q+(u+1)-1=Q+u := by omega
  rw [eq] at h
  have prod := Nat.mul_le_mul_left u h
  have hmul : (u+1)*(u*slots Q (u+1))≤(u+1)*Q := by nlinarith only [size,prod]
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

theorem compressed_witness {n : ℕ} (m s : ℕ) (size : n=m+s) (hm : 0 < m) (enough : (m-1)^2≤2^s)
    (H : Submodule F (Cube n)) {b : ℕ} (high : n≤finrank F H+b) :
    ∃ z∈H, 2*(m-1)*(representatives (input m s size hm) z).card≤b*2^n := by
  obtain ⟨z,hz,cap⟩ := rounded_witness m s size hm H high
  refine ⟨z,hz,?_⟩
  have cost := slots_cost hm (Nat.pow_pos (by decide : 0<2)) enough
  have h := Nat.mul_le_mul_left (m-1) cap
  have bound := Nat.mul_le_mul_right (b*2^m) cost
  rw [show (2:ℕ)^n=2^m*2^s by rw [size,pow_add]]
  nlinarith only [h,bound]

theorem parameters {n : ℕ} (hn : 32≤n) :
    let s := 2*Nat.clog 2 n
    1<n-s ∧ (n-s-1)^2≤2^s := by
  let t := Nat.log 2 n
  have cl : Nat.clog 2 n ≤ t+1 := (Nat.clog_le_iff_le_pow (by decide)).2
    (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le
  have five : 5≤t := (show 5=Nat.log 2 32 by decide) ▸ Nat.log_mono_right hn
  have grow (j : ℕ) (hj : 5≤j) : 5*j≤2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ];omega
  have sm := (grow t five).trans (Nat.pow_log_le_self _ (show n≠0 by omega))
  have pow := Nat.le_pow_clog (by decide : 1<2) n
  constructor
  · omega
  · have hh := Nat.pow_le_pow_left ((Nat.sub_le (n-2*Nat.clog 2 n) 1).trans ((Nat.sub_le n (2*Nat.clog 2 n)).trans pow)) 2
    simpa only [←pow_mul,Nat.mul_comm (Nat.clog 2 n)] using hh

theorem every_dimension {n : ℕ} (hn : 32≤n) :
    ∃ A : Finset (Cube n), 2*A.card=2^n ∧ ∀ (H : Submodule F (Cube n)) (b : ℕ),
      n≤finrank F H+b → ∃ z∈H, 2*(n-2*Nat.clog 2 n-1)*(representatives A z).card≤b*2^n := by
  let s := 2*Nat.clog 2 n
  let m := n-s
  have hp := parameters hn
  change 1 < m ∧ (m-1)^2≤2^s at hp
  have sm : s≤n := by have := hp.1; dsimp [m] at this; omega
  have eq : n=m+s := (Nat.sub_add_cancel sm).symm
  exact ⟨input m s eq (by omega),half_input m s eq (by omega),
    fun H _ dim => compressed_witness m s eq (by omega) hp.2 H dim⟩

end Green51UnevenAddresses

#print axioms Green51UnevenAddresses.slots_cap
#print axioms Green51UnevenAddresses.slots_cost
#print axioms Green51UnevenAddresses.compressed_witness
#print axioms Green51UnevenAddresses.parameters
#print axioms Green51UnevenAddresses.every_dimension
