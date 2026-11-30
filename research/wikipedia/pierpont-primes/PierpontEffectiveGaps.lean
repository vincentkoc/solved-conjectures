import PierpontCompositePeriod

/-! Explicit side lengths for translated prime-free squares and the coprime-exponent ray. -/
namespace PierpontPrime.FactorWindows
open Finset

private theorem product_bound {ι : Type*} [Fintype ι] (a b : ι → ℕ) (M : ℕ)
    (ha : ∀ i, a i+1 ≤ M) (hb : ∀ i, b i+1 ≤ M) :
    (∏ i, 2^(a i+1)*3^(b i+1)) ≤ 6^(M*Fintype.card ι) := by
  classical
  calc
    _ ≤ ∏ _i : ι, (2^M*3^M : ℕ) := prod_le_prod' fun i _ =>
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (ha i)) (Nat.pow_le_pow_right (by decide) (hb i))
    _ = _ := by rw [← mul_pow]; simp [← pow_mul]

theorem square_gap (H A B : ℕ) :
    ∃ a b : ℕ, A<a ∧ a≤A+6^(H^3)+1 ∧ B<b ∧ b≤B+6^(H^3)+1 ∧
      ∀ i j : Fin H, ¬ IsPierpontPrime (2^(a+(i:ℕ))*3^(b+(j:ℕ))+1) := by
  let I := Fin H × Fin H
  let f (x : I) := (x.1:ℕ)
  let g (x : I) := (x.2:ℕ)
  obtain ⟨L,pos,bound,whole⟩ := composite_period f g
  have h := product_bound f g H (fun x => x.1.isLt) (fun x => x.2.isLt)
  have sz : L ≤ 6^(H^3) := by
    apply bound.trans
    simpa only [I,Fintype.card_prod,Fintype.card_fin,pow_succ,pow_zero,one_mul,Nat.mul_assoc] using h
  obtain ⟨u,hu,au,ub⟩ := next_translate A L pos
  obtain ⟨v,hv,bv,vb⟩ := next_translate B L pos
  refine ⟨1+L*u,1+L*v,au,by omega,bv,by omega,?_⟩
  intro i j
  simpa only [f,g,value,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using whole (i,j) u v hu hv

theorem ray_gap (H A : ℕ) :
    ∃ a : ℕ, A<a ∧ a≤A+6^((H+1)*H)+1 ∧ ∀ i : Fin H,
      let k := a+(i:ℕ)
      Nat.Coprime k (k+1) ∧ ¬ IsPierpontPrime (2^k*3^(k+1)+1) := by
  let f (i : Fin H) := (i:ℕ)
  let g (i : Fin H) := (i:ℕ)+1
  obtain ⟨L,pos,bound,whole⟩ := composite_period f g
  have h := product_bound f g (H+1) (fun i => by dsimp [f]; omega)
    (fun i => by dsimp [g]; omega)
  have sz : L ≤ 6^((H+1)*H) := bound.trans (by simpa using h)
  obtain ⟨u,hu,au,ub⟩ := next_translate A L pos
  refine ⟨1+L*u,au,by omega,?_⟩
  intro i
  dsimp only
  refine ⟨Nat.coprime_self_add_right.mpr (by simp),?_⟩
  simpa only [f,g,value,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using whole i u u hu hu

#print axioms PierpontPrime.FactorWindows.square_gap
#print axioms PierpontPrime.FactorWindows.ray_gap

end PierpontPrime.FactorWindows
