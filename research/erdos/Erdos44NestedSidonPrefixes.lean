import Erdos44PrescribedDifferences
import Erdos44EveryLargeEndpoint

/-! End-extensions preserve each earlier interval exactly. A nested union
therefore preserves the finite counts and all the prescribed differences. -/

open Finset Filter Erdos44EveryLargeEndpoint Erdos44PrescribedDifferences
  Green39ThetaSpacingInput

namespace Erdos44NestedSidonPrefixes

abbrev Stage := {u : ℕ×Finset ℕ // u.2 ⊆ Icc 1 u.1 ∧ IsSidon (u.2 : Set ℕ)}

def extendsTo (P Q : Stage) : Prop := P.val.1 ≤ Q.val.1 ∧ P.val.2 ⊆ Q.val.2 ∧
  ∀ x∈Q.val.2,x ≤ P.val.1 → x∈P.val.2

theorem trans {P Q R : Stage} (a : extendsTo P Q) (b : extendsTo Q R) : extendsTo P R :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,fun x hx lt => a.2.2 x (b.2.2 x hx (lt.trans a.1)) lt⟩

theorem union_stage (P : Stage) {M : ℕ} (B : Finset ℕ) (le : P.val.1 ≤ M)
    (sub : B ⊆ Ioc P.val.1 M) (sid : IsSidon (↑(P.val.2∪B):Set ℕ)) :
    ∃ Q : Stage, extendsTo P Q ∧ Q.val=(M,P.val.2∪B) := by
  have cover : P.val.2∪B ⊆ Icc 1 M := by
    intro x hx
    rcases mem_union.mp hx with hp|hb
    · obtain ⟨lo,hi⟩ := mem_Icc.mp (P.property.1 hp)
      exact mem_Icc.mpr ⟨lo,hi.trans le⟩
    · obtain ⟨lo,hi⟩ := mem_Ioc.mp (sub hb)
      exact mem_Icc.mpr ⟨by omega,hi⟩
  refine ⟨⟨(M,P.val.2∪B),cover,sid⟩,⟨le,subset_union_left,?_⟩,rfl⟩
  intro x hx ht
  rcases mem_union.mp hx with hp|hb
  · exact hp
  · exact (not_lt_of_ge ht (mem_Ioc.mp (sub hb)).1).elim

theorem step (pnt : MangoldtLimit) (η : ℕ → ℝ) (lim : Tendsto η atTop (nhds 0))
    (H : Set ℕ) (unb : ∀ b,∃ L∈H,b ≤ L) (P : Stage) (d : ℕ) (dp : 0<d) :
    ∃ R : Stage, extendsTo P R ∧ P.val.1<R.val.1 ∧ R.val.1∈H ∧
      (∃ a∈R.val.2,a+d∈R.val.2) ∧
      (1/Real.sqrt 2+η R.val.1)*Real.sqrt R.val.1 ≤ R.val.2.card := by
  obtain ⟨M,B,le,sub,sid,a,ha,hb⟩ := fill P.val.2 P.property.2
    (fun x hx => (mem_Icc.mp (P.property.1 hx)).2) dp
  obtain ⟨Q,pq,eq⟩ := union_stage P B le sub sid
  have dif : ∃ x∈Q.val.2,x+d∈Q.val.2 := by rw [eq];exact ⟨a,ha,hb⟩
  let g := gain Q.val.2.card
  have gp : 0<g/Real.sqrt 2 := div_pos (gain_bounds _).1 (by positivity)
  have large := (every_endpoint pnt Q.val.2
    (fun x hx => (mem_Icc.mp (Q.property.1 hx)).2) Q.property.2).and (lim.eventually_lt_const gp)
  obtain ⟨b,hb⟩ := eventually_atTop.mp large
  obtain ⟨L,hL,bL⟩ := unb b
  obtain ⟨⟨ql,U,sub,sid,dense⟩,slack⟩ := hb L bL
  have newsub : U ⊆ Ioc Q.val.1 L := by
    intro x hx
    obtain ⟨r,s⟩ := mem_Icc.mp (sub hx)
    exact mem_Ioc.mpr ⟨by omega,s⟩
  obtain ⟨R,qr,eq'⟩ := union_stage Q U ql.le newsub sid
  refine ⟨R,trans pq qr,?_,?_,?_,?_⟩
  · rw [eq']; exact pq.1.trans_lt ql
  · rw [eq'];exact hL
  · obtain ⟨a,ha,hb⟩ := dif
    exact ⟨a,qr.2.1 ha,qr.2.1 hb⟩
  · rw [eq']
    apply le_trans (mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)) dense
    change 1/Real.sqrt 2+η L ≤ (1+g)/Real.sqrt 2
    rw [add_div]
    linarith

theorem chain_extends (F : ℕ → Stage) (inc : ∀ n,extendsTo (F n) (F (n+1)))
    {i j : ℕ} (ij : i ≤ j) : extendsTo (F i) (F j) := by
  induction j,ij using Nat.le_induction with
  | base => exact ⟨le_rfl,Subset.rfl,fun _ h _ => h⟩
  | succ j _ ih => exact trans ih (inc j)

def total (F : ℕ → Stage) : Set ℕ := {x | ∃ n,x∈(F n).val.2}

theorem stage_slice (F : ℕ → Stage) (inc : ∀ n,extendsTo (F n) (F (n+1))) (n : ℕ) :
    total F ∩ Set.Icc 1 (F n).val.1 = ((F n).val.2:Set ℕ) := by
  ext x
  constructor
  · rintro ⟨⟨i,hi⟩,_,le⟩
    rcases le_total i n with h|h
    · exact (chain_extends F inc h).2.1 hi
    · exact (chain_extends F inc h).2.2 x hi le
  · intro hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp ((F n).property.1 hx)
    exact ⟨⟨n,hx⟩,lo,hi⟩

theorem total_sidon (F : ℕ → Stage) (inc : ∀ n,extendsTo (F n) (F (n+1))) : IsSidon (total F) := by
  rintro a ⟨i,hi⟩ b ⟨j,hj⟩ c ⟨k,hk⟩ d ⟨l,hl⟩ eq
  let r := i+j+k+l
  have sub {t : ℕ} (h : t ≤ r) := (chain_extends F inc h).2.1
  exact (F r).property.2 a (sub (by dsimp [r];omega) hi) b (sub (by dsimp [r];omega) hj)
    c (sub (by dsimp [r];omega) hk) d (sub (by dsimp [r];omega) hl) eq

end Erdos44NestedSidonPrefixes
