import Erdos44CyclicSeedPacking
import Green33SidonProfile

/-! A finite prime-parameter extension, with an explicit improvement over
the length of a separated pair of blocks. -/

open Finset Erdos44SidonBlockExtension Erdos44CyclicSeedPacking

namespace Erdos44FixedPrefixGain

theorem prime_block {N p : ℕ} (A : Finset ℕ) (sa : IsSidon (A:Set ℕ))
    (old : ∀ a∈A, a ≤ N) (prime : p.Prime)
    (large : scale A.card*(N+2)+128*scale A.card*A.card^2+2 ≤ p-1) :
    ∃ (M : ℕ) (B : Finset ℕ), N<M ∧ B⊆Icc (N+1) M ∧ IsSidon (↑(A∪B):Set ℕ) ∧
      2*scale A.card*M+(p-1)*p ≤ 4*scale A.card*((p-1)*p) ∧
      64*scale A.card*(p-1) ≤ 64*scale A.card*B.card+(p-1) := by
  let K := scale A.card
  let s := p-1
  let Q := s*p
  let W := Q/K
  have sk : 8 ≤ K := by dsimp [K,scale];omega
  have hk : 0 < K := by omega
  have hs : 0 < s := by dsimp [s];omega
  have qp : s ≤ Q := by dsimp [Q];simpa using Nat.mul_le_mul_left s prime.one_le
  have ns : K*(N+2) ≤ s := by dsimp [K,s];omega
  have wn : N+2 ≤ W := (Nat.le_div_iff_mul_le hk).mpr (by simpa [Nat.mul_comm] using ns.trans qp)
  have kq : K ≤ Q := by
    have q := Nat.mul_le_mul_left K (show 1 ≤ N+2 by omega)
    simp only [Nat.mul_one] at q
    exact q.trans (ns.trans qp)
  obtain ⟨wl,wu⟩ := window hk kq
  change K*W ≤ Q at wl
  change Q ≤ 2*K*W at wu
  have five : 5*W ≤ Q := (Nat.mul_le_mul_right W (show 5 ≤ K by omega)).trans wl
  have square : s^2 ≤ Q := by
    dsimp [Q];rw [sq]; exact Nat.mul_le_mul_left s (Nat.sub_le _ _)
  let : Fact p.Prime := ⟨prime⟩
  let : NeZero Q := ⟨(hs.trans_le qp).ne'⟩
  obtain ⟨D,hd,sd⟩ := Green33SidonProfile.cyclic_sidon_seed p
  change D.card=s at hd
  obtain ⟨B,e,f,sub,sid,cap,edge,bad⟩ :=
    extend_seed (Q:=Q) (W:=W) D sd A sa old (by omega) (by omega) (by omega)
  rw [hd] at cap edge
  have budget := collision_budget hs hk square wl wu edge bad
  have counts := retained cap budget (by dsimp [K,s] at *; omega)
  refine ⟨2*Q-W,B,by omega,?_,sid,?_,counts⟩
  · intro x hx
    obtain ⟨xlo,xhi⟩ := mem_Ioc.mp (sub hx)
    exact mem_Icc.mpr ⟨by omega,xhi⟩
  · change 2*K*(2*Q-W)+Q ≤ 4*K*Q
    have h : 2*Q-W+W=2*Q := by omega
    nlinarith only [Nat.mul_le_mul_left (2*K) h.le,wu]

end Erdos44FixedPrefixGain
