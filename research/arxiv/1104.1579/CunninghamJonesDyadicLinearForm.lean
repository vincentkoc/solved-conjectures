import CunninghamJonesDyadicPellIndex
import Mathlib.Analysis.Real.Sqrt

/-! The signed coordinates of a dyadic norm solution give a small nonzero real linear form. -/
namespace CunninghamChain.JonesPellGap

noncomputable def alpha : ℝ := 2+Real.sqrt 3
noncomputable def coefficient (s : ℤ) : ℝ := 37*Real.sqrt 3 + s

private theorem coordinates (n : ℕ) :
    alpha^n=(xx n:ℝ)+Real.sqrt 3*yy n ∧
    (2-Real.sqrt 3)^n=(xx n:ℝ)-Real.sqrt 3*yy n := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  induction n with
  | zero => norm_num [xx,yy,Pell.xn_zero,Pell.yn_zero]
  | succ n ih =>
    have x : xx (n+1)=xx n*2+3*yy n := Pell.xn_succ _ _
    have y : yy (n+1)=xx n+yy n*2 := Pell.yn_succ _ _
    rw [pow_succ,pow_succ,ih.1,ih.2,x,y]
    push_cast
    dsimp [alpha]
    constructor <;> linear_combination (yy n:ℝ)*sq

private theorem coefficients {s : ℤ} (choice : s=64 ∨ s= -64) :
    0<coefficient s ∧ 0<coefficient (-s) ∧ coefficient (-s)<129 ∧
    coefficient s*coefficient (-s)=11 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have nonneg := Real.sqrt_nonneg 3
  have lo : (64:ℝ)<37*Real.sqrt 3 := by nlinarith only [sq,nonneg,sq_nonneg (37*Real.sqrt 3-64)]
  have hi : 37*Real.sqrt 3<(65:ℝ) := by nlinarith only [sq,nonneg,sq_nonneg (37*Real.sqrt 3-65)]
  rcases choice with rfl|rfl <;> norm_num [coefficient] <;> constructor <;> first | linarith | (constructor <;> first | linarith | (constructor <;> nlinarith))

private theorem form_of_coordinates {s : ℤ} {l i : ℕ} (choice : s=64 ∨ s= -64) (large : 7 ≤ l)
    (rep : (s*(xx i:ℤ)+111*yy i).natAbs=2^l) :
    0<coefficient s*alpha^i/2^(l+1)-1 ∧
    coefficient s*alpha^i/2^(l+1)-1<11/(2^(l+1):ℝ)^2 := by
  let P := coefficient s*alpha^i
  let Q := coefficient (-s)*(2-Real.sqrt 3)^i
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have sn := Real.sqrt_nonneg 3
  have less : Real.sqrt 3<2 := by nlinarith
  obtain ⟨cp,cq,bq,prod⟩ := coefficients choice
  have ap : 0<alpha := by dsimp [alpha];positivity
  have p : 0<P := mul_pos cp (pow_pos ap _)
  have q : 0<Q := mul_pos cq (pow_pos (by linarith) _)
  have qlt : Q<129 := lt_of_le_of_lt (mul_le_of_le_one_right cq.le
      (pow_le_one₀ (by linarith : 0 ≤ 2-Real.sqrt 3) (by nlinarith : 2-Real.sqrt 3 ≤ 1))) bq
  have pq : P*Q=11 := calc
    _ = (coefficient s*coefficient (-s))*(alpha*(2-Real.sqrt 3))^i := by dsimp [P,Q];rw [mul_pow];ring
    _ = 11 := by rw [prod,show alpha*(2-Real.sqrt 3)=1 by dsimp [alpha];nlinarith,one_pow,mul_one]
  have diff : P-Q=2*((s:ℝ)*(xx i:ℝ)+111*(yy i:ℝ)) := by
    dsimp [P,Q,coefficient]
    rw [(coordinates i).1,(coordinates i).2]
    push_cast
    linear_combination 74*(yy i:ℝ)*sq
  have val : |(s:ℝ)*(xx i:ℝ)+111*(yy i:ℝ)|=2^l := by
    have e : ((s*(xx i:ℤ)+111*yy i).natAbs:ℤ)=(2:ℤ)^l := by exact_mod_cast rep
    rw [Int.natCast_natAbs] at e
    exact_mod_cast e
  have absdiff : |P-Q|=(2:ℝ)^(l+1) := by rw [diff,abs_mul,val,pow_succ];norm_num;ring
  have big : (128:ℝ)≤2^l := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) large)
  have positive : 0 ≤ P-Q := by
    by_contra! neg
    rw [abs_of_neg neg,pow_succ] at absdiff
    linarith
  rw [abs_of_nonneg positive] at absdiff
  let T : ℝ := 2^(l+1)
  have tp : 0<T := by positivity
  have add : P=T+Q := by change P-Q=T at absdiff;linarith
  have qt : Q*T<11 := by nlinarith only [pq,add,sq_pos_of_pos q,congrArg (fun x : ℝ => x*Q) add]
  change 0<P/T-1 ∧ P/T-1<11/T^2
  have identity : P/T-1=Q/T := by rw [add];field_simp;ring
  rw [identity]
  exact ⟨div_pos q tp, by rw [div_lt_div_iff₀ tp (sq_pos_of_pos tp)]; nlinarith only [mul_lt_mul_of_pos_right qt tp]⟩

theorem small_form_of_norm {l v : ℕ} (large : 7 ≤ l) (eq : 3*v^2=(2^l)^2+11) :
    ∃ s : ℤ, ∃ i : ℕ, (s=64 ∨ s= -64) ∧ 0 < i ∧ i < l+6 ∧
      0<coefficient s*alpha^i/2^(l+1)-1 ∧
      coefficient s*alpha^i/2^(l+1)-1<11/(2^(l+1):ℝ)^2 := by
  obtain ⟨i,pos,small,_,choice⟩ := dyadic_pell_representation (h:=6) (u:=37) (by decide) (by omega) (by decide) eq
  rcases choice with plus|minus
  · refine ⟨64,i,Or.inl rfl,pos,by omega,form_of_coordinates (Or.inl rfl) large ?_⟩
    exact plus
  · refine ⟨-64,i,Or.inr rfl,pos,by omega,form_of_coordinates (Or.inr rfl) large ?_⟩
    rw [show (-64:ℤ)*(xx i:ℤ)+111*yy i = -(2^6*(xx i:ℤ)-3*37*yy i) by ring,Int.natAbs_neg]
    exact minus

#print axioms small_form_of_norm
end CunninghamChain.JonesPellGap
