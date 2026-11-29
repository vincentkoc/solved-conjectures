import Green51FibrePathSeparation
import Green51FibreFrequencyLimits

/-! # Finite interval covers of the set of attainable singleton frequencies -/

open Set
namespace Green51FibreLaws

theorem bits_exponential (b : ℕ → Bool) (i : ℕ) : 2^i ≤ bits b i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => simp only [bits,pow_succ];omega

noncomputable def lengthAt (j d : ℕ) : ℝ := ((1/4:ℝ)^j)^d

theorem budget_power (b : ℕ → Bool) (j d : ℕ) (hd : 0 < d) :
    budget b (j+d) ≤ lengthAt j d := by
  have grow : d*(j+1) ≤ bits b (j+d) := calc
    _ ≤ 2^d*2^j := Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) Nat.lt_two_pow_self
    _ = 2^(j+d) := by rw [pow_add,Nat.mul_comm]
    _ ≤ _ := bits_exponential b _
  rw [Nat.mul_succ,Nat.mul_comm d j] at grow
  have ex : 2*(j*d) ≤ 2*bits b (j+d)-2 := by omega
  have denom : ((4:ℝ)^j)^d ≤ (targets b (j+d):ℝ) := by
    simp only [targets,Nat.cast_pow,Nat.cast_ofNat]
    calc
      _ = (2:ℝ)^(2*(j*d)) := by rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) ex
  rw [budget_eq]
  unfold lengthAt
  rw [one_div_pow,one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) denom

def prolong {j : ℕ} (word : Fin j → Bool) (i : ℕ) : Bool :=
  if h : i<j then word ⟨i,h⟩ else false

noncomputable def interval (j d : ℕ) (word : Fin (j+d) → Bool) : Set ℝ :=
  let top := raw (prolong word) (j+d)
  Icc (top-lengthAt j d) top

theorem intervals_cover (j d : ℕ) (hd : 0 < d) :
    Set.range singletonLimit ⊆ ⋃ word,interval j d word := by
  rintro _ ⟨b,rfl⟩
  let word : Fin (j+d) → Bool := fun i => b i
  apply mem_iUnion.mpr
  refine ⟨word,?_⟩
  have same : ∀ i<j+d,b i=prolong word i := fun i hi => by simp [prolong,hi,word]
  have e := (prefix_agree same).2
  have s := limit_error b (j+d)
  have radius := budget_power b j d hd
  change raw (prolong word) (j+d)-lengthAt j d ≤ singletonLimit b ∧ singletonLimit b ≤ raw (prolong word) (j+d)
  exact ⟨by linarith [s.2],by linarith [s.1]⟩

end Green51FibreLaws
#print axioms Green51FibreLaws.intervals_cover
