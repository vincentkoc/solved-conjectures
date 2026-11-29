import Green35SidonSignedDigits

/-! Signed tests on two prefixes of a positional sign sequence. -/
namespace Green35SidonSignedDigits
open Finset

def rect {k : ℕ} (e : Fin k→ℤ) (m n : ℕ) (f : ℕ→ℤ) : ℤ :=
  ∑ i : Fin k,∑ j : Fin k,if i.val < m ∧ j.val < n then e i*e j*f (i.val+j.val) else 0

def RectBound {k : ℕ} (e : Fin k→ℤ) (m n : ℕ) (C : ℤ) : Prop :=
  ∀ f : ℕ→ℤ, ∀ b : ℤ, (∀ z,|f z| ≤ b) → |rect e m n f| ≤ C*b

private theorem full_rect {k : ℕ} (e : Fin k→ℤ) {m n : ℕ} (hm : k ≤ m) (hn : k ≤ n) (f : ℕ→ℤ) :
    rect e m n f=∑ i : Fin k,∑ j : Fin k,e i*e j*f (i.val+j.val) := by
  simp [rect,fun i : Fin k => i.isLt.trans_le hm,fun j : Fin k => j.isLt.trans_le hn]

private theorem extend_first {k : ℕ} (e : Fin k→ℤ) {m : ℕ} (hm : k ≤ m) (n : ℕ) (f : ℕ→ℤ) :
    rect e m n f=rect e k n f := by simp [rect,fun i : Fin k => i.isLt.trans_le hm]

private theorem swap_rect {k : ℕ} (e : Fin k→ℤ) (m n : ℕ) (f : ℕ→ℤ) : rect e m n f=rect e n m f := by
  unfold rect
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  apply sum_congr rfl;intro i _
  simp only [and_comm,Nat.add_comm i.val j.val,mul_comm (e i) (e j)]

/-- Split each prefix into blocks indexed by its leading digit. Only one block
per prefix can have a nonzero length strictly below the block size. -/
theorem tensor_rect {k l : ℕ} (a : Fin k→ℤ) (e : Fin l→ℤ) (m n : ℕ) (f : ℕ→ℤ) :
    rect (tensor a e) m n f =
      ∑ i : Fin k,∑ j : Fin k,a i*a j*
        rect e (m-l*i.val) (n-l*j.val) (fun z => f (l*(i.val+j.val)+z)) := by
  have segment (g : Fin (k*l)→ℤ) : (∑ x,g x)=∑ i : Fin k,∑ r : Fin l,g (finProdFinEquiv (i,r)) := by
    simpa only [Fintype.sum_prod_type] using (finProdFinEquiv.sum_comp g).symm
  unfold rect
  rw [segment]
  apply sum_congr rfl;intro i _
  simp_rw [segment fun y : Fin (k*l) => _]
  rw [sum_comm]
  apply sum_congr rfl;intro j _
  simp only [tensor,Equiv.symm_apply_apply,mul_sum,mul_ite,mul_zero]
  apply sum_congr rfl;intro r _
  apply sum_congr rfl;intro s _
  have fi : (finProdFinEquiv (i,r)).val=r.val+l*i.val := rfl
  have fj : (finProdFinEquiv (j,s)).val=s.val+l*j.val := rfl
  rw [fi,fj]
  have hi : r.val+l*i.val < m ↔ r.val < m-l*i.val := by omega
  have hj : s.val+l*j.val < n ↔ s.val < n-l*j.val := by omega
  simp only [hi,hj]
  split_ifs
  · rw [show r.val+l*i.val+(s.val+l*j.val)=l*(i.val+j.val)+(r.val+s.val) by ring]
    ring
  · rfl

private def flag (q : ℕ) (i : Fin 16) : ℤ := if i.val=q then 1 else 0

private theorem flag_sum (q : ℕ) : 0 ≤ ∑ i : Fin 16, flag q i ∧ (∑ i : Fin 16,flag q i) ≤ 1 := by
  by_cases h : q < 16
  · let a : Fin 16 := ⟨q,h⟩
    have eq (i : Fin 16) : i.val=q ↔ i=a := by change i.val=a.val ↔ i=a; exact Fin.ext_iff.symm
    simp [flag,eq]
  · have miss (i : Fin 16) : i.val≠q := by omega
    simp [flag,miss]

private theorem block_extreme {l : ℕ} (positive : 0 < l) (m i : ℕ) (diff : i≠m/l) :
    m-l*i=0 ∨ l ≤ m-l*i := by
  rcases lt_or_gt_of_ne diff with before|after
  · right
    have s : (i+1)*l ≤ m := (Nat.le_div_iff_mul_le positive).mp before
    rw [Nat.add_mul,one_mul,Nat.mul_comm i] at s
    omega
  · left
    have s : m < i*l := (Nat.div_lt_iff_lt_mul positive).mp after
    rw [Nat.mul_comm i] at s
    omega

private theorem cell_bound {l : ℕ} (hl : 0 < l) {e : Fin l→ℤ} {G : ℤ} (good : 0≤G)
    (full : TestBound e G) (half : ∀ n,RectBound e l n (6*G))
    (both : ∀ m n, RectBound e m n (8*G))
    (m n : ℕ) (i j : Fin 16) (f : ℕ→ℤ) (b : ℤ) (hf : ∀ z, |f z|≤b) :
    |rect e (m-l*i.val) (n-l*j.val) f| ≤
      (G*b)*(1+6*flag (m/l) i+6*flag (n/l) j+8*flag (m/l) i*flag (n/l) j) := by
  have bp := (abs_nonneg (f 0)).trans (hf 0)
  have X := mul_nonneg good bp
  have left : 0≤flag (m/l) i := by unfold flag;split <;> norm_num
  have right : 0≤flag (n/l) j := by unfold flag;split <;> norm_num
  by_cases zero : m-l*i.val=0 ∨ n-l*j.val=0
  · have vanish : rect e (m-l*i.val) (n-l*j.val) f=0 := by
      rcases zero with z|z <;> simp [z,rect]
    rw [vanish,abs_zero]
    positivity
  have half1 (h : l ≤ m-l*i.val) :
      |rect e (m-l*i.val) (n-l*j.val) f| ≤ (6*G)*b := by
    rw [extend_first e h];exact half _ _ _ hf
  have half2 (h : l ≤ n-l*j.val) :
      |rect e (m-l*i.val) (n-l*j.val) f| ≤ (6*G)*b := by
    rw [swap_rect,extend_first e h];exact half _ _ _ hf
  by_cases a : i.val=m/l <;> by_cases c : j.val=n/l
  · apply (both (m-l*i.val) (n-l*j.val) f b hf).trans
    simp only [flag,a,c,if_true,mul_one]
    nlinarith only [X]
  · have nfull := (block_extreme hl n j.val c).resolve_left (fun h => zero (Or.inr h))
    apply (half2 nfull).trans
    simp only [flag,a,c,if_true,if_false,mul_zero,add_zero,mul_one]
    nlinarith only [X]
  · have mfull := (block_extreme hl m i.val a).resolve_left (fun h => zero (Or.inl h))
    apply (half1 mfull).trans
    simp only [flag,a,c,if_true,if_false,mul_zero,add_zero,mul_one]
    nlinarith only [X]
  · have mfull := (block_extreme hl m i.val a).resolve_left (fun h => zero (Or.inl h))
    have nfull := (block_extreme hl n j.val c).resolve_left (fun h => zero (Or.inr h))
    rw [full_rect e mfull nfull]
    simpa [flag,a,c] using full f b hf

private theorem flag_budget (m n : ℕ) (X : ℤ) :
    (∑ i : Fin 16,∑ j : Fin 16,
      X*(1+6*flag m i+6*flag n j+8*flag m i*flag n j)) =
      X*(256+96*(∑ i : Fin 16,flag m i)+96*(∑ j : Fin 16,flag n j)+
        8*(∑ i : Fin 16,flag m i)*(∑ j : Fin 16,flag n j)) := by
  simp_rw [←mul_sum]
  congr 1
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  simp_rw [←mul_sum]
  simp_rw [←sum_mul]
  ring_nf
  rw [←sum_mul]
  ring

private theorem tensor_prefix_budget {l : ℕ} (hl : 0 < l) {e : Fin l→ℤ} {G : ℤ} (good : 0≤G)
    (full : TestBound e G) (half : ∀ n,RectBound e l n (6*G))
    (both : ∀ m n,RectBound e m n (8*G))
    (m n : ℕ) (f : ℕ→ℤ) (b : ℤ) (hf : ∀ z,|f z|≤b) :
    |rect (tensor seed e) m n f| ≤ (G*b)*(256+96*(∑ i : Fin 16,flag (m/l) i)+
      96*(∑ j : Fin 16,flag (n/l) j)+8*(∑ i : Fin 16,flag (m/l) i)*(∑ j : Fin 16,flag (n/l) j)) := by
  have unit (i : Fin 16) : |seed i|=1 := by unfold seed;split <;> norm_num
  rw [tensor_rect,←flag_budget]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro j _
  simp only [abs_mul,unit,one_mul]
  exact cell_bound hl good full half both m n i j _ b (fun z => hf _)

private theorem full_flag {l : ℕ} (hl : 0 < l) :
    (∑ i : Fin 16,flag (16*l/l) i)=0 := by
  have miss (i : Fin 16) : i.val≠16 := by omega
  simp [Nat.mul_div_cancel _ hl,flag,miss]

/-- Every prefix rectangle is uniformly controlled. A prefix against the full
block costs a factor six and two prefixes cost a factor eight. -/
theorem prefix_signs (d : ℕ) : ∃ e : Fin (16^d)→ℤ, (∀ i,e i=1 ∨ e i= -1) ∧
    TestBound e ((62:ℤ)^d) ∧ (∀ n,RectBound e (16^d) n (6*62^d)) ∧
    (∀ m n,RectBound e m n (8*62^d)) := by
  induction d with
  | zero =>
    let e : Fin (16^0)→ℤ := fun _ => 1
    have unit (m n : ℕ) (f : ℕ→ℤ) (b : ℤ) (hf : ∀ z,|f z|≤b) : |rect e m n f|≤b := by
      have bp := (abs_nonneg _).trans (hf 0)
      simp [rect,e]
      split <;> simp_all
    refine ⟨e,fun _ => Or.inl rfl,?_,?_,?_⟩
    · intro f b hf; simpa [e] using hf 0
    · intro n f b hf;have bp := (abs_nonneg _).trans (hf 0)
      simpa using (unit 1 n f b hf).trans (by linarith : b≤6*b)
    · intro m n f b hf;have bp := (abs_nonneg _).trans (hf 0)
      simpa using (unit m n f b hf).trans (by linarith : b≤8*b)
  | succ d ih =>
    obtain ⟨e,sgn,full,half,both⟩ := ih
    rw [pow_succ',pow_succ']
    refine ⟨tensor seed e,?_,tensor_bound seed_bound full,?_,?_⟩
    · intro i
      unfold tensor
      rcases sgn (finProdFinEquiv.symm i).2 with h|h <;> rw [h] <;> unfold seed <;> split <;> norm_num
    · intro n f b hf
      have X : 0 ≤ (62:ℤ)^d*b := mul_nonneg (by positivity) ((abs_nonneg _).trans (hf 0))
      have upper := tensor_prefix_budget (by positivity) (by positivity) full half both (16*16^d) n f b hf
      rw [full_flag (by positivity)] at upper
      apply upper.trans
      have s := (flag_sum (n/16^d)).2
      have bd := mul_le_mul_of_nonneg_left s X
      nlinarith only [bd,X]
    · intro m n f b hf
      have X : 0 ≤ (62:ℤ)^d*b := mul_nonneg (by positivity) ((abs_nonneg _).trans (hf 0))
      apply (tensor_prefix_budget (by positivity) (by positivity) full half both m n f b hf).trans
      obtain ⟨sp,sm⟩ := flag_sum (m/16^d)
      obtain ⟨tp,tm⟩ := flag_sum (n/16^d)
      have pair := mul_le_mul sm tm tp (by norm_num : (0:ℤ)≤1)
      have a := mul_le_mul_of_nonneg_left sm X
      have c := mul_le_mul_of_nonneg_left tm X
      have t := mul_le_mul_of_nonneg_left pair X
      nlinarith only [a,c,t,X]

/-- Restricting a bounded square prefix to its actual index type preserves the bound. -/
theorem prefix_test {k K : ℕ} (fits : k≤K) (e : Fin K→ℤ) {C : ℤ}
    (rectBound : RectBound e k k C) :
    TestBound (fun i : Fin k => e (Fin.castLE fits i)) C := by
  intro f b bounded
  let emb := Fin.castLE fits
  have inj : Function.Injective emb := fun _ _ h => Fin.ext (congrArg (fun i : Fin K => i.val) h)
  have index : univ.filter (fun i : Fin K => i.val < k)=univ.image emb := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro below
      exact ⟨⟨i.val,below⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  have restricted (g : Fin K→ℤ) :
      (∑ i : Fin K,if i.val < k then g i else 0)=∑ j : Fin k,g (emb j) := by
    rw [←sum_filter,index]
    exact sum_image inj.injOn
  have eq : rect e k k f=∑ i : Fin k,∑ j : Fin k,e (emb i)*e (emb j)*f (i.val+j.val) := by
    unfold rect
    trans ∑ i : Fin K,if i.val < k then ∑ j : Fin k,e i*e (emb j)*f (i.val+j.val) else 0
    · apply sum_congr rfl;intro i _
      by_cases hi : i.val < k
      · simp only [hi,true_and,if_true]
        exact restricted _
      · simp [hi]
    · exact restricted _
  simpa only [eq] using rectBound f b bounded

#print axioms prefix_test
#print axioms prefix_signs
#print axioms tensor_rect
end Green35SidonSignedDigits
