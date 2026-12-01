import HosoyaMirroredCatalanIdentity
import HosoyaProductsOfShiftedSquares

/-! Every nonempty symmetric collection has nonsquare product at every sufficiently late centre. -/
namespace Arxiv.«2211.10788».MirroredSquareClasses
open Finset Filter
open scoped Classical
noncomputable section

theorem abs_offset (h : ℕ) : |radiusOffset h|=(Nat.fib h:ℤ)^2 := by
  simp [radiusOffset,abs_mul,abs_pow]

theorem offset_ne {a b : ℕ} (pa : 0 < a) (lt : a < b) : radiusOffset a ≠ radiusOffset b := by
  intro eq
  have ab := congrArg (abs : ℤ → ℤ) eq
  rw [abs_offset,abs_offset] at ab
  have same : Nat.fib a^2=Nat.fib b^2 := by exact_mod_cast ab
  have twins : Nat.fib a=Nat.fib b := by nlinarith only [same,sq_nonneg ((Nat.fib a:ℤ)-(Nat.fib b:ℤ))]
  by_cases two : 2≤a
  · exact (Nat.fib_lt_fib two |>.mpr lt).ne twins
  have one : a=1 := by omega
  subst a
  by_cases bb : b=2
  · subst b;exact (by decide : radiusOffset 1 ≠ radiusOffset 2) eq
  have h := (Nat.fib_lt_fib (m:=2) (by decide)).mpr (show 2 < b by omega)
  rw [←twins] at h
  exact (by decide : ¬ Nat.fib 2 < Nat.fib 1) h

theorem radii_distinct {A : Finset ℕ} (positive : ∀ a ∈ A,0 < a) :
    Set.InjOn radiusOffset (A:Set ℕ) := by
  intro a ha b hb eq
  rcases lt_trichotomy a b with lt|same|gt
  · exact (offset_ne (positive a ha) lt eq).elim
  · exact same
  · exact (offset_ne (positive b hb) gt eq.symm).elim

def mirrorPair (s : HosoyaNeighbor) (H n h : ℕ) :=
  s.value (n+H-h)*s.value (n+H+h)

theorem bank_for_sign (s : HosoyaNeighbor) (H : ℕ) {A : Finset ℕ} (ne : A.Nonempty)
    (positive : ∀ a ∈ A,0 < a) {b : ℤ} (nz : b≠0) :
    ∀ᶠ n : ℕ in atTop, ¬ IsSquare (∏ h ∈ A, ((s.value (n+H):ℤ)^2+b*radiusOffset h)) := by
  have nd (a : ℕ) (h : a ∈ A) : b*radiusOffset a ≠ 0 := by
    apply mul_ne_zero nz
    unfold radiusOffset
    exact mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by exact_mod_cast (Nat.fib_pos.mpr (positive a h)).ne'))
  have inj : Set.InjOn (fun h => b*radiusOffset h) (A:Set ℕ) := by
    intro a ha j hj eq
    exact radii_distinct positive ha hj (mul_left_cancel₀ nz eq)
  have lim := nonsquare_bank_at_large_inputs ne nd inj
  have g : Tendsto (fun n => s.value (n+H)) atTop atTop :=
    (value_grows s).comp (tendsto_add_atTop_nat H)
  exact g.eventually lim

theorem eventual_mirror_independence (s : HosoyaNeighbor) (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A ⊆ Icc 1 H, A.Nonempty → ¬ IsSquare (∏ h ∈ A,mirrorPair s H n h) := by
  have point (A : Finset ℕ) (sub : A ⊆ Icc 1 H) (ne : A.Nonempty) :
      ∀ᶠ n : ℕ in atTop, ¬ IsSquare (∏ h ∈ A,mirrorPair s H n h) := by
    have pos (a : ℕ) (ha : a ∈ A) := (mem_Icc.mp (sub ha)).1
    filter_upwards [bank_for_sign s H ne pos (by decide : (-11:ℤ)≠0),
      bank_for_sign s H ne pos (by decide : (11:ℤ)≠0)] with n neg plus
    have map : ((∏ h ∈ A,mirrorPair s H n h:ℕ):ℤ)=∏ h ∈ A,
        ((s.value (n+H):ℤ)^2+((-11)*(-1)^(n+H))*radiusOffset h) := by
      push_cast
      apply prod_congr rfl
      intro h mem
      simpa only [mirrorPair,Int.natCast_mul,value] using mirror_formula (mem_Icc.mp (sub mem)).2 s n
    have sign : (-1:ℤ)^(n+H)=1 ∨ (-1:ℤ)^(n+H)= -1 := neg_one_pow_eq_or ℤ (n+H)
    rintro ⟨y,eq⟩
    have eqi := congrArg (fun a : ℕ => (a:ℤ)) eq
    rw [map] at eqi
    rcases sign with hh|hh
    · apply neg;refine ⟨y,?_⟩;simpa [hh] using eqi
    · apply plus;refine ⟨y,?_⟩;simpa [hh] using eqi
  have all : ∀ᶠ n : ℕ in atTop, ∀ A ∈ (Icc 1 H).powerset, A.Nonempty → ¬IsSquare (∏ h ∈ A,mirrorPair s H n h) := by
    apply (eventually_all_finset _).mpr
    intro A mem
    by_cases ne : A.Nonempty
    · filter_upwards [point A (mem_powerset.mp mem) ne] with n h using fun _ => h
    · exact Eventually.of_forall fun _ a => (ne a).elim
  simpa only [mem_powerset] using all

#print axioms eventual_mirror_independence
end
end Arxiv.«2211.10788».MirroredSquareClasses
