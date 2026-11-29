import HosoyaBinarySpectrum

/-! The two endpoint coefficients have negative square ratio when the middle frequency cancels. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Finsupp
noncomputable section
variable {K : Type*} [Field K]

private theorem endpoints_differ {a b c d : K}
    (ab : a≠b) (neg : a≠ -b) (d0 : d≠0) (mix : a*d=b*c) : a*c≠b*d := by
  intro swap
  have h : (a-b)*(a+b)*d=0 := by linear_combination a*mix+b*swap
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab) (fun z => neg (eq_neg_of_add_eq_zero_left z))) d0 h

private theorem pair_coord {x y u v A B U V : K} (xy : x≠y) (A0 : A≠0) (B0 : B≠0)
    (eq : single x A + single y B = single u U + single v V) :
    (x=u ∧ y=v ∧ A=U ∧ B=V) ∨ (x=v ∧ y=u ∧ A=V ∧ B=U) := by
  classical
  have obs {z : K} (h : (single x A + single y B : K →₀ K) z ≠ 0) : z=u ∨ z=v := by
    by_contra! miss
    rw [eq] at h
    simp [miss.1.symm,miss.2.symm] at h
  have hx := obs (z:=x) (by simp [xy.symm,A0])
  have hy := obs (z:=y) (by simp [xy,B0])
  have atx := DFunLike.congr_fun eq x
  have aty := DFunLike.congr_fun eq y
  rcases hx with rfl|rfl <;> rcases hy with hy|hy
  · exact (xy hy.symm).elim
  · subst v
    exact Or.inl ⟨rfl,rfl,by simpa [xy.symm] using atx,by simpa [xy] using aty⟩
  · subst u
    exact Or.inr ⟨rfl,rfl,by simpa [xy.symm] using atx,by simpa [xy] using aty⟩
  · exact (xy hy.symm).elim

/-- Orient the two root pairs so their inner products agree. The endpoint
frequencies and coefficients are then forced up to exchanging the target roots. -/
theorem aligned_parameters {a b c d u v A B C D U V : K}
    (ab : a≠b) (neg : a≠ -b) (cd : c≠d) (a0 : a≠0) (d0 : d≠0)
    (A0 : A≠0) (B0 : B≠0) (C0 : C≠0) (D0 : D≠0) (mix : a*d=b*c)
    (eq : ∀ n : ℕ, (A*a^n+B*b^n)*(C*c^n+D*d^n)=U*u^n+V*v^n) :
    A*D+B*C=0 ∧
    ((a*c=u ∧ b*d=v ∧ A*C=U ∧ B*D=V) ∨ (a*c=v ∧ b*d=u ∧ A*C=V ∧ B*D=U)) := by
  classical
  have ac_ad : a*c≠a*d := mul_left_cancel₀ a0 |>.mt cd
  have ad_bd : a*d≠b*d := mul_right_cancel₀ d0 |>.mt ab
  have ac_bd := endpoints_differ ab neg d0 mix
  have spec := product_spectrum eq
  rw [←mix,add_assoc (single (a*c) _),←single_add] at spec
  have endpoint (z : K) (h : (single (a*c) (A*C)+single (a*d) (A*D+B*C)+single (b*d) (B*D) : K →₀ K) z≠0) :
      z=u ∨ z=v := by
    by_contra! miss
    rw [spec] at h
    simp [miss.1.symm,miss.2.symm] at h
  have left := endpoint (a*c) (by simp [ac_ad.symm,ac_bd.symm,A0,C0])
  have right := endpoint (b*d) (by simp [ac_bd,ad_bd,B0,D0])
  have mid : a*d≠u ∧ a*d≠v := by
    rcases left with l|l <;> rcases right with r|r <;> grind
  have cancel := DFunLike.congr_fun spec (a*d)
  have zero : A*D+B*C=0 := by simpa [ac_ad,ad_bd.symm,mid.1.symm,mid.2.symm] using cancel
  refine ⟨zero, pair_coord ac_bd (mul_ne_zero A0 C0) (mul_ne_zero B0 D0) ?_⟩
  simpa [zero] using spec

#print axioms aligned_parameters
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
