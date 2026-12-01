import Erdos33SquareRootWeights

/-! Count every target with a periodic square-root multiplicity and a
regularized radial weight. The estimates allow the square zero. -/

open Finset Real Erdos33ArcsineSteps Erdos33ResidueProgressionBounds Erdos33SquareRootWeights

namespace Erdos33FiniteWeightedCover

abbrev Code (q : ℕ) := Σ _a : ℕ, Σ _b : ZMod q, ℕ

def codes {q : ℕ} [NeZero q] (X : ℕ) (A : Finset ℕ) : Finset (Code q) :=
  A.sigma fun a => univ.sigma fun b : ZMod q => indices X a b

def output {q : ℕ} (c : Code q) : ℕ := c.1+(c.2.1.val+q*c.2.2)^2

theorem cast_output {q : ℕ} [NeZero q] (a : ℕ) (b : ZMod q) (j : ℕ) :
    (output (q:=q) ⟨a,b,j⟩ : ZMod q) = (a:ZMod q)+b^2 := by
  simp [output]

def covers (A : Finset ℕ) (X : ℕ) : Prop := ∀ n ≤ X,∃ a∈A,∃ s : ℕ,a+s^2=n

theorem lift_target {q X : ℕ} [NeZero q] (A : Finset ℕ) (cv : covers A X)
    (n : ℕ) (hn : n ≤ X) : ∃ c∈codes (q:=q) X A,output c=n := by
  obtain ⟨a,ha,s,eq⟩ := cv n hn
  refine ⟨⟨a,(s:ZMod q),s/q⟩,mem_sigma.mpr ⟨ha,mem_sigma.mpr ⟨mem_univ _,root_membership (eq ▸ hn)⟩⟩,?_⟩
  simpa only [output,ZMod.val_natCast,Nat.mod_add_div] using eq

theorem weighted_coverage {q X : ℕ} [NeZero q] (A : Finset ℕ) (cv : covers A X)
    (g : ℕ → ℝ) (pos : ∀ n,0 ≤ g n) :
    ∑ n∈range (X+1),g n ≤ ∑ c∈codes (q:=q) X A,g (output c) := by
  classical
  let pick (n : ℕ) := if h : n ≤ X then (lift_target (q:=q) A cv n h).choose else ⟨0,0,0⟩
  have ok (n : ℕ) (h : n∈range (X+1)) : pick n∈codes (q:=q) X A ∧ output (pick n)=n := by
    have hn := Nat.le_of_lt_succ (mem_range.mp h)
    simpa only [pick,dif_pos hn] using (lift_target (q:=q) A cv n hn).choose_spec
  calc
    _ = ∑ n∈range (X+1),g (output (pick n)) := sum_congr rfl (fun n hn => by rw [(ok n hn).2])
    _ ≤ _ := sum_through pick (fun n hn => (ok n hn).1) (by
      intro n hn m hm eq
      simpa only [(ok n hn).2,(ok m hm).2] using congrArg output eq)
      (fun c => g (output c)) (fun c _ => pos (output c))

theorem row_bound {q X : ℕ} [NeZero q] (A : Finset ℕ) (old : ∀ a∈A,a ≤ X)
    (i : ZMod q) {t : ℝ} (tp : 0<t) :
    (∑ c∈codes (q:=q) X A, (roots i (output c):ℝ)*target ((X:ℝ)+t^2) (output c)) ≤
      (∑ a∈A,(row i a:ℝ))*(π/(2*q)+1/t) := by
  classical
  simp only [codes,sum_sigma,cast_output,sum_mul]
  apply sum_le_sum
  intro a ha
  simp only [row,Nat.cast_sum,sum_mul]
  apply sum_le_sum
  intro b _
  simp only [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simpa only [output,Nat.cast_add,Nat.cast_pow,Nat.cast_mul] using root_upper X a (old a ha) b tp

theorem target_lower {q X J : ℕ} [NeZero q] (room : q*J+q ≤ X+1)
    (i : ZMod q) {t : ℝ} (tp : 0<t) :
    2*(sqrt ((X:ℝ)+t^2)-sqrt ((X:ℝ)+t^2-q*J)) ≤
      ∑ n∈range (X+1),(roots i n:ℝ)*target ((X:ℝ)+t^2) n := by
  classical
  let Y := (X:ℝ)+t^2
  let P := (univ : Finset (ZMod q))×ˢrange J
  let loc (v : ZMod q×ℕ) := q*(v.2+1)+v.1.val
  have hq := NeZero.pos q
  have inside : (q:ℝ)*J<Y := by
    have cap : q*J ≤ X := by omega
    have cap' : (q:ℝ)*J ≤ X := by exact_mod_cast cap
    dsimp [Y];nlinarith only [cap',sq_pos_of_pos tp]
  have maps (x : ZMod q×ℕ) (hx : x∈P) : loc x∈range (X+1) := by
    have ub := mem_range.mp (mem_product.mp hx).2
    have rb := x.1.val_lt
    have b := Nat.mul_le_mul_left q (show x.2+1 ≤ J by omega)
    apply mem_range.mpr
    dsimp [loc];omega
  have castloc (x : ZMod q×ℕ) : (loc x:ZMod q)=x.1 := by simp [loc]
  have inj : Set.InjOn loc P := by
    intro a _ b _ e
    have r : a.1=b.1 := by simpa only [castloc] using congrArg (fun n : ℕ => (n:ZMod q)) e
    have r' := congrArg ZMod.val r
    dsimp [loc] at e
    have := Nat.eq_of_mul_eq_mul_left hq (show q*(a.2+1)=q*(b.2+1) by omega)
    exact Prod.ext r (by omega)
  have masssum : (∑ b : ZMod q,(roots i b:ℝ))=q := by exact_mod_cast total_roots i
  calc
    _ ≤ (q:ℝ)*∑ j∈range J,target Y (q*(j+1)) := target_prefix (by exact_mod_cast hq) J inside
    _ = ∑ v∈P,(roots i v.1:ℝ)*target Y (q*((v.2:ℝ)+1)) := by
      simp only [P,sum_product,←mul_sum,←sum_mul,masssum]
    _ ≤ ∑ v∈P,(roots i (loc v):ℝ)*target Y (loc v) := by
      apply sum_le_sum
      intro v hv
      rw [castloc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply target_mono
      · dsimp [loc];push_cast;linarith only [Nat.cast_nonneg (α:=ℝ) v.1.val]
      · have lim : loc v ≤ X := Nat.le_of_lt_succ (mem_range.mp (maps v hv))
        have lim' : (loc v:ℝ) ≤ X := by exact_mod_cast lim
        dsimp [Y];nlinarith only [lim',sq_pos_of_pos tp]
    _ ≤ _ := sum_through loc maps inj (fun n : ℕ => (roots i n:ℝ)*target Y n)
      (fun n _ => mul_nonneg (Nat.cast_nonneg _) (by unfold target;positivity))

theorem certificate {q X J : ℕ} [NeZero q] (room : q*J+q ≤ X+1) (A : Finset ℕ)
    (old : ∀ a∈A,a ≤ X) (cv : covers A X) (i : ZMod q) {t : ℝ} (tp : 0<t) :
    2*(sqrt ((X:ℝ)+t^2)-sqrt ((X:ℝ)+t^2-q*J)) ≤
      (∑ a∈A,(row i a:ℝ))*(π/(2*q)+1/t) :=
  (target_lower room i tp).trans
    ((weighted_coverage (q:=q) A cv _ (fun _ => mul_nonneg (Nat.cast_nonneg _)
      (by unfold target;positivity))).trans (row_bound A old i tp))

end Erdos33FiniteWeightedCover
