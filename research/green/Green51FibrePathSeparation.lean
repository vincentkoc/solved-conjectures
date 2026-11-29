import Green51FibrePrefixLimits

/-! # A singleton-fibre limit distinguishes every infinite binary path -/

namespace Green51FibreLaws

theorem prefix_agree {b c : ℕ → Bool} {j : ℕ} (agree : ∀ i < j,b i=c i) :
    bits b j=bits c j ∧ raw b j=raw c j := by
  induction j with
  | zero => simp [bits,raw_start]
  | succ j ih =>
    obtain ⟨eqBits,eqRaw⟩ := ih (fun i hi => agree i (Nat.lt_succ_of_lt hi))
    have eqBit := agree j (Nat.lt_succ_self j)
    constructor
    · simp only [bits,eqBits,eqBit]
    · simp only [raw_step,weight,slots,fieldSize,width,eqRaw,eqBits,eqBit]

theorem first_split {b c : ℕ → Bool} {j : ℕ} (agree : ∀ i < j,b i=c i)
    (left : b j=false) (right : c j=true) :
    singletonLimit b+splitGap (slots b j) ≤ singletonLimit c := by
  obtain ⟨eb,er⟩ := prefix_agree agree
  let k : ℝ := slots b j
  have ek : (slots c j:ℝ)=k := by simp [slots,k,eb]
  have el : (fieldSize b j:ℝ)=k := by simp [fieldSize,width,left,k,slots]
  have eh : (fieldSize c j:ℝ)=2*k := by simp [fieldSize,width,right,k,slots,eb,pow_succ,mul_comm]
  have eqL : weight b j=cost k k := by unfold weight;rw [el]
  have eqR : weight c j=cost k (2*k) := by unfold weight;rw [ek,eh]
  have rb : budget c (j+1)=allowance (k*(2*k)) := by simp only [budget,slots_succ,Nat.cast_mul,ek,eh]
  have hk : 2 ≤ k := by dsimp only [k];exact_mod_cast (field_range b j).1
  have l := (limit_error b (j+1)).1
  have r := (limit_error c (j+1)).2
  rw [raw_step,eqL,er] at l
  rw [raw_step,eqR,rb] at r
  change singletonLimit b+splitGap k ≤ singletonLimit c
  linarith [(split_exact hk).1]

theorem singleton_injective : Function.Injective singletonLimit := by
  intro b c eq
  by_contra different
  have diff : ∃ i,b i ≠ c i := Classical.not_forall.mp (fun same => different (funext same))
  let j := Nat.find diff
  have split : b j ≠ c j := Nat.find_spec diff
  have before (i) (hi : i<j) : b i=c i := by
    by_contra bad
    exact (Nat.not_lt_of_ge (Nat.find_min' diff bad)) hi
  have strict {u v : ℕ → Bool} (earlier : ∀ i<j,u i=v i) (l : u j=false) (r : v j=true) :
      singletonLimit u < singletonLimit v := by
    have hk : (2:ℝ) ≤ slots u j := by exact_mod_cast (field_range u j).1
    linarith [first_split earlier l r,(split_exact hk).2]
  cases l : b j <;> cases r : c j
  · exact split (l.trans r.symm)
  · exact (strict before l r).ne eq
  · exact (strict (fun i hi => (before i hi).symm) r l).ne eq.symm
  · exact split (l.trans r.symm)

end Green51FibreLaws
#print axioms Green51FibreLaws.singleton_injective
