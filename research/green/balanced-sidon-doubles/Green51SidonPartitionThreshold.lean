import Green51BinarySidonColorings

/-! # Dimension threshold for simultaneous Sidon thinning -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green51SidonThinning
open scoped Classical
local notation "F" => ZMod 2

def rank_cap (n : ℕ) := 2*(Nat.log 2 n+Nat.log 2 (Nat.log 2 n+1)+6)

theorem rank_cap_mono : Monotone rank_cap := by
  intro n m h
  have hn := Nat.log_mono_right (b:=2) h
  have hq := Nat.log_mono_right (b:=2) (Nat.add_le_add_right hn 1)
  unfold rank_cap
  omega

theorem partition_capacity (n : ℕ) :
    let t := 16*(n+1)*(Nat.log 2 n+1)
    t^2+1<2^(rank_cap n) ∧ (2^n+1)*(2*2^(n*(rank_cap n+1)))<2^t := by
  let L := Nat.log 2 n
  let J := Nat.log 2 (L+1)
  let t := 16*(n+1)*(L+1)
  let k := 2*(L+J+6)
  have np : n+1≤2^(L+1) := Nat.lt_pow_succ_log_self (by decide) n
  have lp : L+1<2^(J+1) := Nat.lt_pow_succ_log_self (by decide) (L+1)
  have tp : t<2^(L+J+6) := calc
    t ≤ 16*2^(L+1)*(L+1) := by dsimp [t]; gcongr
    _ < 16*2^(L+1)*2^(J+1) := Nat.mul_lt_mul_of_pos_left lp (by positivity)
    _ = _ := by simp only [pow_add];ring
  have sq : t^2+1<2^k := by
    have low := Nat.pow_le_pow_left (show t+1≤2^(L+J+6) from tp) 2
    have pos : 0<t := by dsimp [t];positivity
    rw [←pow_mul] at low
    dsimp [k]
    rw [Nat.mul_comm 2 (L+J+6)]
    nlinarith
  have jl : J≤L := by have z : J<L+1 := Nat.log_lt_self 2 (by omega : L+1≠0);omega
  have pk : k+1≤4*L+13 := by dsimp [k];omega
  have limit : n+2+n*(k+1)<t := by
    have bound := Nat.mul_le_mul_left n pk
    dsimp [t]
    nlinarith only [bound,Nat.zero_le (n*L),Nat.zero_le n,Nat.zero_le L]
  have count : 2^n+1 ≤ 2^(n+1) := by rw [pow_succ];have := Nat.two_pow_pos n;omega
  refine ⟨sq,?_⟩
  change (2^n+1)*(2*2^(n*(k+1)))<2^t
  calc
    _ ≤ 2^(n+1)*(2*2^(n*(k+1))) := Nat.mul_le_mul_right _ count
    _ = 2^(n+2+n*(k+1)) := by rw [pow_add,show n+2=(n+1)+1 by omega,pow_succ];ring
    _ < _ := Nat.pow_lt_pow_right (by decide) limit

theorem uniform_partition {n : ℕ} (S : Finset (Cube n)) (sidon : unique_pairs S) :
    ∃ A⊆S,A.card=S.card/2 ∧
      maxCosetDim F (Cube n) (↑(A+A):Set _)≤rank_cap n ∧
      maxCosetDim F (Cube n) (↑((S\A)+(S\A)):Set _)≤rank_cap n := by
  have c : S.card≤2^n := by simpa [Cube,Fintype.card_pi] using S.card_le_univ
  have h := partition_capacity n
  exact flat_partition S sidon h.1 ((Nat.mul_le_mul_right _ (Nat.add_le_add_right c 1)).trans_lt h.2)

end Green51SidonThinning

#print axioms Green51SidonThinning.rank_cap
#print axioms Green51SidonThinning.rank_cap_mono
#print axioms Green51SidonThinning.partition_capacity
#print axioms Green51SidonThinning.uniform_partition
