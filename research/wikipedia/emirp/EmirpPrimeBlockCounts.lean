import Mathlib

/-! Rescaling the prime-counting asymptotic in fixed decimal blocks. -/
namespace Emirp.Orientation

open Finset Filter Real
open scoped Topology

noncomputable def count (P : ℕ → Prop) (X : ℕ) := by
  classical
  exact ((range X).filter (fun n => n.Prime ∧ P n)).card

noncomputable def block (P : ℕ → Prop) (A B : ℕ) := by
  classical
  exact ((Ico A B).filter (fun n => n.Prime ∧ P n)).card

def asymptotic (P : ℕ → Prop) (c : ℝ) : Prop :=
  Tendsto (fun X : ℕ => (count P X:ℝ)*log X/X) atTop (𝓝 c)

def ProgressionCounts : Prop := ∀ q a : ℕ, 0<q → a<q → a.Coprime q →
  asymptotic (fun n => n%q=a) (1/(q.totient:ℝ))

theorem count_block (P : ℕ → Prop) {A B : ℕ} (le : A ≤ B) :
    count P B = count P A+block P A B := by
  classical
  let S := (range A).filter fun n => n.Prime ∧ P n
  let T := (Ico A B).filter fun n => n.Prime ∧ P n
  have eq : (range B).filter (fun n => n.Prime ∧ P n)=S∪T := by
    ext n
    simp only [S,T,mem_filter,mem_range,mem_union,mem_Ico]
    grind
  have dis : Disjoint S T := disjoint_left.mpr (by
    intro n hn ht
    have h := mem_range.mp (mem_filter.mp hn).1
    have l := (mem_Ico.mp (mem_filter.mp ht).1).1
    omega)
  simpa [count,block,S,T] using congrArg Finset.card eq |>.trans (card_union_of_disjoint dis)

theorem stretched_count {P : ℕ → Prop} {c : ℝ} (hyp : asymptotic P c) (a : ℕ) (pos : 0<a) :
    Tendsto (fun N : ℕ => (count P (a*N):ℝ)*log N/N) atTop (𝓝 ((a:ℝ)*c)) := by
  have grow : Tendsto (fun N : ℕ => a*N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N pos) tendsto_id
  have small : Tendsto (fun N : ℕ => log (a:ℝ)/log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have lim := (hyp.comp grow).div ((tendsto_const_nhds (x:=(1:ℝ))).add small) (by norm_num)
  have res := lim.const_mul (a:ℝ)
  simp only [add_zero,div_one] at res
  apply res.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with N big
  have an : (a:ℝ)≠0 := by exact_mod_cast pos.ne'
  have nn : (N:ℝ)≠0 := by positivity
  have logN : log (N:ℝ)≠0 := (Real.log_pos (by exact_mod_cast big)).ne'
  have loga : 0 ≤ log (a:ℝ) := Real.log_nonneg (by exact_mod_cast pos)
  have den : log (a:ℝ)+log (N:ℝ)≠0 := by linarith [Real.log_pos (by exact_mod_cast big : 1<(N:ℝ))]
  change (a:ℝ)*(((count P (a*N):ℝ)*log ((a*N:ℕ):ℝ)/((a*N:ℕ):ℝ))/(1+log (a:ℝ)/log (N:ℝ)))=_
  rw [Nat.cast_mul,Real.log_mul an nn]
  field_simp
  ring

theorem scaled_block {P : ℕ → Prop} {c : ℝ} (hyp : asymptotic P c) {a b : ℕ}
    (lo : 0<a) (ord : a≤b) :
    Tendsto (fun N : ℕ => (block P (a*N) (b*N):ℝ)*log N/N) atTop (𝓝 (((b:ℝ)-a)*c)) := by
  have h := (stretched_count hyp b (lo.trans_le ord)).sub (stretched_count hyp a lo)
  rw [sub_mul]
  apply h.congr'
  filter_upwards with N
  have eq := count_block P (Nat.mul_le_mul_right N ord)
  have e := congrArg (fun n : ℕ => (n:ℝ)) eq
  push_cast at e
  rw [e]
  ring

#print axioms Emirp.Orientation.count_block
#print axioms Emirp.Orientation.stretched_count
#print axioms Emirp.Orientation.scaled_block

end Emirp.Orientation
