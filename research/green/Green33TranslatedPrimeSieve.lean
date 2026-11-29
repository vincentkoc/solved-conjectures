import Green33PrimeDensitySieve

/-! A translated short interval sparsity criterion using prime divisors
from the class three modulo four. -/
namespace Green33TraceParity
open Finset Green33OrderSieve

private theorem common_cutoff (S:Finset ℕ) (bad:ℕ→ℕ→ℕ→Prop)
    (ex:∀ p∈S,∃ c:ℝ,0<c ∧ ∃ L:ℕ,∀ r m q:ℕ,L ≤ r → (m:ℝ) ≤ c*r → bad r m q → ¬p∣q) :
    ∃ c:ℝ,0<c ∧ ∃ L:ℕ,∀ r m q:ℕ,L ≤ r → (m:ℝ) ≤ c*r → bad r m q → ∀ p∈S,¬p∣q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,0,by simp⟩
  | @insert p S fresh ih =>
    obtain ⟨c,cp,L,cut⟩:=ex p (mem_insert_self ..)
    obtain ⟨d,dp,M,rest⟩:=ih (fun p hp=>ex p (mem_insert_of_mem hp))
    refine ⟨min c d,lt_min cp dp,max L M,?_⟩
    intro r m q big small happens t ht
    rcases mem_insert.mp ht with rfl|mem
    · exact cut r m q ((le_max_left ..).trans big)
        (small.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg _))) happens
    · exact rest r m q ((le_max_right ..).trans big)
        (small.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _))) happens t mem

/-- If each fixed prime three modulo four is excluded below a positive
scale, every sufficiently long translated interval contains an arbitrarily
small fraction of witnesses, uniformly in its offset. -/
theorem translated_sieve (bad:ℕ→ℕ→ℕ→Prop) [∀ r m,DecidablePred (bad r m)]
    (ex:∀ p:ℕ,p.Prime → p%4 = 3 → ∃ c:ℝ,0<c ∧ ∃ L:ℕ,∀ r m q:ℕ,
      L ≤ r → (m:ℝ) ≤ c*r → bad r m q → ¬p∣q) {ε:ℝ} (ep:0<ε) :
    ∃ c:ℝ,0<c ∧ ∃ L:ℕ,∀ r m b:ℕ,L ≤ r → L ≤ m → (m:ℝ) ≤ c*r →
      (((range m).filter fun i=>bad r m (b+i)).card:ℝ) ≤ ε*m := by
  classical
  obtain ⟨S,ok,thin⟩:=sparse_period_class (M:=4) 3 (by decide) (show 0<ε/2 by positivity)
  obtain ⟨c,cp,L,cut⟩:=common_cutoff S bad (fun p hp=>ex p (ok p hp).1 (ok p hp).2)
  let P:=period S
  have pn:0<P:=prod_pos (fun p hp=>(ok p hp).1.pos)
  refine ⟨c,cp,max L P,?_⟩
  intro r m b big long small
  let keep (i:ℕ):Prop:=bad r m (b+i)
  have cop (i:ℕ) (hi:keep i):P.Coprime (i+b) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply (ok p hp).1.coprime_iff_not_dvd.mpr
    rw [add_comm i b]
    exact cut r m (b+i) ((le_max_left ..).trans big) small hi p hp
  have cnt:=shifted_count P m b pn keep cop
  have ratio:((m/P:ℕ):ℝ)*P ≤ m:=by exact_mod_cast Nat.div_mul_le_self m P
  have le:(P:ℝ) ≤ m:=by exact_mod_cast ((le_max_right ..).trans long : P ≤ m)
  have scale:(((m/P:ℕ):ℝ)+1)*P ≤ 2*m := by linarith only [ratio,le]
  have lift:((((range m).filter keep).card:ℕ):ℝ) ≤ (((m/P:ℕ):ℝ)+1)*P.totient :=by exact_mod_cast cnt
  have pos:0 ≤ (((m/P:ℕ):ℝ)+1):=by positivity
  have a:=mul_le_mul_of_nonneg_left thin pos
  have t:=mul_le_mul_of_nonneg_left scale (show 0 ≤ ε/2 by positivity)
  change ((((range m).filter keep).card:ℕ):ℝ) ≤ _
  nlinarith only [lift,a,t]

#print axioms translated_sieve
end Green33TraceParity
