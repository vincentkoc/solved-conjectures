import Green51PriorityRareTranslations

/-! # Half-density upper examples in every dimension -/

open scoped Pointwise

open Finset Green50Downsets Green50Sharp Green51PopularLayers Green51PriorityAddress
open scoped Classical
namespace Green51PriorityCube

theorem dimension_budget {n : ℕ} (hn : 0 < n) :
    ∃ m s t : ℕ, m+1 = 2^s ∧ (m+1)*(s+1)+t = n ∧ n ≤ 2*(Nat.log 2 n+1)*(m+1) := by
  let L := Nat.log 2 n+1
  let q := n/L
  have hL : 0 < L := Nat.succ_pos _
  have small : L ≤ n := Nat.succ_le_of_lt (Nat.log_lt_self 2 hn.ne')
  have qpos : 0 < q := (Nat.div_pos small hL)
  let s := Nat.log 2 q
  let a := 2^s
  have ha : 0 < a := by dsimp [a]; positivity
  have fits : a*(s+1) ≤ n := calc
    a*(s+1) ≤ q*L := Nat.mul_le_mul (Nat.pow_log_le_self _ qpos.ne') (Nat.succ_le_succ (Nat.log_mono_right (Nat.div_le_self ..)))
    _ ≤ n := Nat.div_mul_le_self ..
  have low : q < a*2 := by simpa only [a,s,Nat.pow_succ] using Nat.lt_pow_succ_log_self (b:=2) (by decide) q
  have end_ : n < a*2*L := (Nat.div_lt_iff_lt_mul hL).mp low
  refine ⟨a-1,s,n-a*(s+1),by omega,?_,?_⟩
  · rw [show a-1+1=a by omega]
    omega
  · change n ≤ 2*L*(a-1+1)
    rw [show a-1+1=a by omega]
    nlinarith only [end_]

theorem counterexample {n : ℕ} (hn : 0 < n) :
    ∃ A : Finset (Cube n), 2*A.card = 2^n ∧ ∀ b : ℕ, ∀ S : AffineSubspace (ZMod 2) (Cube n),
      (S:Set (Cube n)).Nonempty → n ≤ Module.finrank (ZMod 2) S.direction+b →
      ∃ z∈S,n*(representatives A z).card ≤ 8*b*(Nat.log 2 n+1)*2^n := by
  obtain ⟨m,s,t,power,dim,ratio⟩ := dimension_budget hn
  let e : Positions m s t ≃ Fin n := Fintype.equivOfCardEq (by
    simp only [Positions,Index,Fintype.card_fin,Fintype.card_sum,Fintype.card_prod]
    nlinarith only [dim])
  let code : Cube s ≃ Index m := Fintype.equivOfCardEq (by simpa [Cube,Index] using power.symm)
  refine ⟨selected e code,selected_half e code,?_⟩
  intro b S live hdim
  obtain ⟨z,hz,rare⟩ := rare_on_flat e code S live hdim
  refine ⟨z,hz,?_⟩
  calc n*(representatives (selected e code) z).card ≤
          (2*(Nat.log 2 n+1)*(m+1))*(representatives (selected e code) z).card := Nat.mul_le_mul_right _ ratio
       _ = 2*(Nat.log 2 n+1)*((m+1)*(representatives (selected e code) z).card) := by ring
       _ ≤ 2*(Nat.log 2 n+1)*(4*b*2^n) := Nat.mul_le_mul_left _ rare
       _ = _ := by ring

end Green51PriorityCube

#print axioms Green51PriorityCube.dimension_budget
#print axioms Green51PriorityCube.counterexample
