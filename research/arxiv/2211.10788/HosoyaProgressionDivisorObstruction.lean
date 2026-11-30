import HosoyaProgressionFixedCounts

/-! A prime dividing the diagonal on a progression supplies a projective root at that offset. -/
namespace Arxiv.«2211.10788».OddHosoyaAction
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem progression_root_of_pair {x y : ZMod p} {n r : ℕ} (nz : x≠0 ∨ y≠0)
    (zero : upperIndexForm x y n r=0) : 0<projectiveCount n r p := by
  rw [projectiveCount_eq]
  change 0<(univ.filter _).card
  rw [card_pos]
  by_cases h : y=0
  · subst y
    have xn := nz.resolve_right (by simp)
    refine ⟨none,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change upperIndexForm (1:ZMod p) 0 n r=0
    have sc := upperIndexForm_scale x 1 0 r n
    simp only [mul_one,mul_zero,zero] at sc
    exact (mul_eq_zero.mp sc.symm).resolve_left (pow_ne_zero _ xn)
  · refine ⟨some (x/y),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    change upperIndexForm (x/y) 1 n r=0
    have sc := upperIndexForm_scale y (x/y) 1 r n
    rw [show y*(x/y)=x by field_simp,mul_one,zero] at sc
    exact (mul_eq_zero.mp sc.symm).resolve_left (pow_ne_zero _ h)

theorem progression_hit_has_root {n r k : ℕ} (hit : p∣lucasFibonacciSum (r+n*k)) :
    0<projectiveCount n r p := by
  cases k with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero] at hit
    simp [projectiveCount,hit]
  | succ k =>
    let x := (Nat.fib k : ZMod p)
    let y := (Nat.fib (k+1) : ZMod p)
    have nz : x≠0 ∨ y≠0 := by
      by_contra! same
      have h := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff ..).mp same.1) ((ZMod.natCast_eq_zero_iff ..).mp same.2)
      rw [show (Nat.fib k).gcd (Nat.fib (k+1))=1 from Nat.fib_coprime_fib_succ k] at h
      exact (Fact.out : p.Prime).not_dvd_one h
    apply progression_root_of_pair (x:=x) (y:=y) nz
    have form := upperIndexForm_map (Nat.castRingHom (ZMod p)) (Nat.fib k) (Nat.fib (k+1)) n r
    rw [upperIndexForm_fibonacci] at form
    exact form.symm.trans ((ZMod.natCast_eq_zero_iff ..).mpr hit)

#print axioms progression_hit_has_root
end
end Arxiv.«2211.10788».OddHosoyaAction
