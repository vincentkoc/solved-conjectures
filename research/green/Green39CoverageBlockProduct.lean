import Green39CoveredBlockEntrance
import Green39DecreasingEventProducts
import Green39ProgressionSliceSandwich

/-! # A finite lower bound for coverage by a template with few exits -/

open Finset Green39CoveredBlockEntrance Green39WeightedSubsetAverage
open Green39ForcedBernoulliSampling Green39IndependentHitting Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39CoverageBlockProduct

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem flip (s q : ℝ) (v : Finset X → ℝ) :
    avg s q univ v = avg q s univ (fun A => v Aᶜ) := by
  classical
  simp only [avg,powerset_univ,card_univ]
  let e : Finset X ≃ Finset X := ⟨fun A => Aᶜ,fun A => Aᶜ,compl_compl,compl_compl⟩
  rw [←e.sum_comp (fun A => s^A.card*q^(Fintype.card X-A.card)*v A)]
  apply sum_congr rfl
  intro A _
  have le := card_le_univ A
  change s^(Aᶜ : Finset X).card*q^(Fintype.card X-(Aᶜ : Finset X).card)*v Aᶜ = _
  rw [card_compl,Nat.sub_sub_self le,mul_comm (s^_)]

theorem product {I : Type*} {s q : ℝ} (norm : s+q=1) (sp : 0 ≤ s) (qp : 0 ≤ q)
    (P : I → Finset X → Prop) (up : ∀ i,∀ {A B : Finset X}, A⊆B → P i A → P i B) (D : Finset I) :
    (∏ i∈D,avg s q univ (fun A => mark (P i A))) ≤ avg s q univ (fun A => mark (∀ i∈D,P i A)) := by
  have bound := Green39DecreasingEventProducts.product (s:=q) (t:=s) (by linarith) qp sp
    (fun i (A : Finset X) => P i Aᶜ)
    (fun i _ _ sub h => up i (compl_subset_compl.mpr sub) h) D
  simpa only [flip s q] using bound

variable {p : ℕ} [NeZero p]

def fullBlock (U A : Finset (ZMod p)) (x : ZMod p) (l : ℕ) :=
  ∀ j<l,x+(j:ZMod p)∈A+U

theorem block_lower {s q : ℝ} (norm : s+q=1) (sp : 0 ≤ s) (qp : 0 ≤ q)
    (U : Finset (ZMod p)) (x : ZMod p) (l : ℕ) :
    1-q^U.card*(1+(l:ℝ)*s*(exits U).card) ≤ avg s q univ (fun A => mark (fullBlock U A x l)) := by
  have bound := probability norm sp qp U x l
  let bad := fun A : Finset (ZMod p) => ∃ j<l,x+(j:ZMod p)∉A+U
  have pair := linear s q 1 1 univ (fun A => mark (bad A)) (fun A => mark (fullBlock U A x l))
  have identity (A : Finset (ZMod p)) : mark (bad A)+mark (fullBlock U A x l)=1 := by
    by_cases yes : fullBlock U A x l
    · have no : ¬bad A := fun ⟨j,hj,h⟩ => h (yes j hj)
      simp [mark,no,yes]
    · have hit : bad A := by simpa [bad,fullBlock] using yes
      simp [mark,yes,hit]
  simp only [one_mul,identity,constant norm] at pair
  change avg s q univ (fun A => mark (bad A)) ≤ _ at bound
  linarith

theorem bernoulli {s q : ℝ} (norm : s+q=1) (sp : 0 ≤ s) (qp : 0 ≤ q)
    (U : Finset (ZMod p)) {l : ℕ} (lp : 0<l) (base : 0 ≤ 1-q^U.card*(1+(l:ℝ)*s*(exits U).card)) :
    (1-q^U.card*(1+(l:ℝ)*s*(exits U).card))^(p/l+1) ≤
      avg s q univ (fun A : Finset (ZMod p) => mark (A+U=univ)) := by
  let D := range (p/l+1)
  let P := fun (i : ℕ) (A : Finset (ZMod p)) => fullBlock U A (↑(i*l)) l
  have up (i : ℕ) {A B : Finset (ZMod p)} (sub : A⊆B) (h : P i A) : P i B := by
    intro j hj
    obtain ⟨a,ha,u,hu,eq⟩ := mem_add.mp (h j hj)
    exact mem_add.mpr ⟨a,sub ha,u,hu,eq⟩
  have same (A : Finset (ZMod p)) : (∀ i∈D,P i A) ↔ A+U=univ := by
    constructor
    · intro h
      apply eq_univ_of_forall
      intro x
      let i := x.val/l
      let j := x.val%l
      have mem : i∈D := mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt x.val_lt)))
      have ok := h i mem j (Nat.mod_lt _ lp)
      have restore : (↑(i*l):ZMod p)+(j:ZMod p)=x := by
        rw [←Nat.cast_add,show i*l+j=x.val from Nat.div_add_mod' ..,ZMod.natCast_zmod_val]
      rwa [restore] at ok
    · intro eq i _ j _
      rw [eq]
      exact mem_univ _
  have h := product norm sp qp P (fun i _ _ => up i) D
  simp_rw [same] at h
  refine le_trans ?_ h
  calc
    _ = ∏ _∈D,(1-q^U.card*(1+(l:ℝ)*s*(exits U).card)) := by simp [D]
    _ ≤ _ := prod_le_prod (fun _ _ => base) (fun i _ => block_lower norm sp qp U _ l)

#print axioms product
#print axioms block_lower
#print axioms bernoulli

end Green39CoverageBlockProduct
