import Green51LocalDimensionKeys
import Green51HyperplaneDeficitTails

/-! # Finite bounds on localized exceptional dimensions and complete runs -/

open scoped Pointwise

open Finset Green51CircuitQuantization Green51UnevenAddresses
open scoped Classical
namespace Green51CorrectionDistribution

noncomputable def localRare (X W T : ℕ) := (Ico X (X+W)).filter
  (fun n => 2*(n+1-T)*value n 1≤ 2^n)

theorem local_count {X W T : ℕ} (large : 2*radius T≤ X) :
    X^2*(localRare X W T).card≤
      (2*radius T+1)*(X^2+8*2^T*(W+2*radius T+1)) := by
  let R := radius T
  let Q := 2^T
  let J := keys X W Q R
  let band (b : ℕ) := Icc (Q/b-R) (Q/b+R)
  have xp : 0< X := by dsimp [radius] at large;omega
  have reserve : 16*(T+1)≤ X := by dsimp [radius] at large;omega
  have inside : localRare X W T⊆J.biUnion band := by
    intro n hn
    obtain ⟨iv,weak⟩ := mem_filter.mp hn
    obtain ⟨start,stop⟩ := mem_Ico.mp iv
    obtain ⟨k,kk,lo,hi⟩ := common_scale start reserve weak
    apply mem_biUnion.mpr
    refine ⟨k,mem_filter.mpr ⟨kk,?_⟩,mem_Icc.mpr ?_⟩
    · dsimp [Q,R];omega
    · dsimp [Q,R];omega
  have bound := (card_le_card inside).trans card_biUnion_le
  have len (k : ℕ) : (band k).card≤ 2*R+1 := by dsimp only [band];rw [Nat.card_Icc];omega
  have sum := sum_le_sum (s:=J) (fun k (_ : k∈J) => len k)
  rw [sum_const,nsmul_eq_mul] at sum
  have a := Nat.mul_le_mul_left (X^2) (bound.trans sum)
  have b := Nat.mul_le_mul_left (2*R+1) (key_count (W:=W) (Q:=Q) large xp)
  change (2*R+1)*(X^2*J.card)≤ (2*R+1)*(X^2+8*Q*(W+2*R+1)) at b
  change _≤ (2*R+1)*(X^2+8*Q*(W+2*R+1))
  nlinarith only [a,b]

theorem full_run_bound {X W T : ℕ} (large : 2*radius T≤ X)
    (sparse : 16*(2*radius T+1)*2^T≤ X^2)
    (full : ∀ n∈Ico X (X+W), 2*(n+1-T)*value n 1≤ 2^n) :
    W≤ 3*(2*radius T+1) := by
  have eq : localRare X W T=Ico X (X+W) := by
    ext n
    exact mem_filter.trans ⟨And.left,fun h => ⟨h,full n h⟩⟩
  have cnt := local_count (W:=W) large
  rw [eq,Nat.card_Ico, Nat.add_sub_cancel_left] at cnt
  let A := 2*radius T+1
  let V := X^2
  let Q := 2^T
  change 16*A*Q≤ V at sparse
  change V*W≤ A*(V+8*Q*(W+2*radius T+1)) at cnt
  rw [show W+2*radius T+1=W+A by dsimp [A];omega] at cnt
  have scaled := Nat.mul_le_mul_right (W+A) sparse
  have final : V*W≤ V*(3*A) := by nlinarith only [cnt,scaled]
  have xp : 0< X := by dsimp [radius] at large;omega
  exact Nat.le_of_mul_le_mul_left final (by dsimp [V];positivity)

end Green51CorrectionDistribution

#print axioms Green51CorrectionDistribution.localRare
#print axioms Green51CorrectionDistribution.local_count
#print axioms Green51CorrectionDistribution.full_run_bound
