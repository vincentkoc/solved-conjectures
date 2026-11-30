import Green51RectangleProbabilityLimits
import Green51FaithfulSumLifts

/-! # The half-density boundary at exact square-root input size -/

open scoped Pointwise

open Finset Filter Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles
open scoped Classical Pointwise Topology
namespace Green51RectangularGraphFlats
local notation "F" => ZMod 2

noncomputable def odd_chart (m : ℕ) : Cube (2*m+1)≃ₗ[F] Cube (m+1)×Cube m :=
  LinearEquiv.ofFinrankEq _ _ (by simp [Cube,Module.finrank_prod];omega)

theorem odd_example {a : ℝ} (ha : a<1-Real.exp (-1)) : ∀ᶠ m : ℕ in atTop,
    ∃ A : Finset (Cube (2*m+1)), A.card=2^(m+1) ∧ a*(2:ℝ)^(2*m+1)≤(A+A).card ∧
      Nat.log 2 (2*m+1)-2≤ maxCosetDim F (Cube (2*m+1)) (↑(A+A):Set _) ∧
      maxCosetDim F (Cube (2*m+1)) (↑(A+A):Set _)≤block_dim (2*m+1) := by
  classical
  let δ := 1-Real.exp (-1)-a
  have dp : 0<δ := sub_pos.mpr ha
  filter_upwards [(odd_joint odd_chart dp).eventually_lt_const (by norm_num : (0:ℝ)<1)] with m small
  let E := odd_chart m
  let B := odd_bad E δ
  have miss : ∃ f, f∉B := by
    by_contra! h
    have eq : B=univ := eq_univ_of_forall h
    change fraction B<1 at small
    rw [eq,fraction,card_univ,Fintype.card_fun,Nat.cast_pow,div_self (by positivity)] at small
    exact lt_irrefl _ small
  obtain ⟨f,out⟩ := miss
  have good : |density E.toEquiv f-(1-Real.exp (-1))|<δ ∧ Nat.log 2 (2*m+1)-2≤odd_rank E f ∧
      odd_rank E f≤block_dim (2*m+1) := by simpa [B,odd_bad] using out
  let A := sample E.toEquiv f
  have c (j : ℕ) : Fintype.card (Cube j)=2^j := by simp [Cube,Fintype.card_pi]
  refine ⟨A,(sample_card ..).trans (c _),?_,good.2⟩
  have v := (abs_lt.mp good.1).1
  change -(1-Real.exp (-1)-a)<density E.toEquiv f-(1-Real.exp (-1)) at v
  have more : a<density E.toEquiv f := by linarith
  rw [density,c,c,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,lt_div_iff₀ (by positivity)] at more
  rw [show (2:ℝ)^(2*m+1)=2^(m+1)*2^m by rw [←pow_add];congr 1;omega]
  exact more.le

theorem even_exclusion {m : ℕ} (hm : 2≤ m) (A : Finset (Cube (2*m))) (sz : A.card≤2^m) :
    2*(A+A).card < 2^(2*m) := by
  have pair := Green51QuotientLifts.binary_pair_bound A
  have monot := Nat.choose_le_choose 2 sz
  have b := pair.trans (Nat.add_le_add_right monot 1)
  let q := 2^m
  have four : 4≤q := Nat.pow_le_pow_right (by decide : 0<2) hm
  rw [Nat.choose_two_right] at b
  change _ ≤ q*(q-1)/2+1 at b
  have msub := congrArg (q*·) (show q-1+1=q by omega)
  have mod := Nat.div_mul_le_self (q*(q-1)) 2
  have eq : 2^(2*m)=q*q := by change _=2^m*2^m;rw [←pow_add];congr 1;omega
  rw [eq]
  nlinarith only [msub,mod,b,four]

theorem half_density_parity : ∀ᶠ n : ℕ in atTop,
    (∃ A : Finset (Cube n), A.card=2^((n+1)/2) ∧ 2^n≤2*(A+A).card ∧
      maxCosetDim F (Cube n) (↑(A+A):Set _)≤block_dim n) ↔ Odd n := by
  have grow : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    omega
  filter_upwards [grow.eventually (odd_example half_below),eventually_ge_atTop 4] with n ex big
  constructor
  · rintro ⟨A,sz,mass,_⟩
    by_contra notodd
    have he : Even n := Nat.not_odd_iff_even.mp notodd
    obtain ⟨d,hd⟩ := he
    have hn : n=2*d := by omega
    clear hd
    subst n
    have sz' : A.card≤2^d := sz.le.trans_eq (congrArg (fun j : ℕ => 2^j) (by omega))
    exact (even_exclusion (m:=d) (by omega) A sz').not_ge mass
  · intro odd
    have eq : 2*(n/2)+1=n := by obtain ⟨v,hv⟩ := odd;omega
    obtain ⟨A,sz,den,_,cap⟩ := ex
    have rn : (2:ℝ)^(2*(n/2)+1)≤2*((A+A).card:ℝ) := by linarith
    have nat : 2^(2*(n/2)+1)≤2*(A+A).card := by exact_mod_cast rn
    have w : ∃ B : Finset (Cube (2*(n/2)+1)), B.card=2^((2*(n/2)+1+1)/2) ∧
        2^(2*(n/2)+1)≤2*(B+B).card ∧ maxCosetDim F (Cube (2*(n/2)+1)) (↑(B+B):Set _)≤block_dim (2*(n/2)+1) :=
      ⟨A,sz.trans (congrArg (fun j : ℕ => 2^j) (by omega)),nat,cap⟩
    exact eq ▸ w

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.odd_chart
#print axioms Green51RectangularGraphFlats.odd_example
#print axioms Green51RectangularGraphFlats.even_exclusion
#print axioms Green51RectangularGraphFlats.half_density_parity
