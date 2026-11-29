import CunninghamPairedDivisorLevels

/-! Affine rows of the two canonical recurrences at a common positive seed. -/
namespace CunninghamChain.SameSeedPatterns

/-- The Boolean label is true for the first kind and false for the second. -/
abbrev Site := Bool × ℕ

def slope (w : Site) : ℕ := 2^w.2
def intercept (w : Site) : ℕ := if w.1 then 2*slope w-1 else 1
def term (p : ℕ) (w : Site) : ℕ :=
  if w.1 then firstKindTerm p w.2 else secondKindTerm p w.2

theorem affine_term (n : ℕ) (w : Site) : term (n+1) w = slope w*n+intercept w := by
  rcases w with ⟨b,i⟩
  cases b <;> simp only [term,intercept,slope,Bool.false_eq_true,if_false,if_true]
  · induction i with
    | zero => simp [secondKindTerm]
    | succ i ih => rw [secondKindTerm,ih,pow_succ];rw [show 2*(2^i*n+1)-1=2*(2^i*n)+1 by omega];ring
  · induction i with
    | zero => simp [firstKindTerm]
    | succ i ih =>
      have h : 0 < (2:ℕ)^i := by positivity
      rw [firstKindTerm,ih,pow_succ]
      have e : 2*2^i-1+1=2*2^i := by omega
      have f : 2*(2^i*2)-1+1=2*(2^i*2) := by omega
      nlinarith

theorem term_lower (p : ℕ) (hp : 0<p) (w : Site) : p≤term p w := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [affine_term]
  have sp : 0<slope w := by unfold slope;positivity
  have le := Nat.le_mul_of_pos_left n sp
  have hp' : 0 < intercept w := by unfold intercept;split <;> omega
  omega

private theorem crossing {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (eq : a*(2*b-1)=b) : a=1 ∧ b=1 := by
  have step := Nat.le_mul_of_pos_left (2*b-1) ha
  have eqb : b=1 := by omega
  simp_all

/-- Equal rational roots force equal labelled sites, apart from the common seed. -/
theorem proportional_sites (u v : Site)
    (eq : slope u*intercept v = slope v*intercept u) :
    u=v ∨ u.2=0 ∧ v.2=0 := by
  rcases u with ⟨b,i⟩
  rcases v with ⟨c,j⟩
  have hi : 0 < (2:ℕ)^i := by positivity
  have hj : 0 < (2:ℕ)^j := by positivity
  have one {e : ℕ} (he : (2:ℕ)^e=1) : e=0 :=
    Nat.pow_right_injective (by decide : 1<(2:ℕ)) (by simpa using he : (2:ℕ)^e=2^0)
  cases b <;> cases c <;> simp [slope,intercept] at eq ⊢
  · exact Or.inl eq
  · obtain ⟨a,d⟩ := crossing hi hj eq
    exact ⟨one a,one d⟩
  · obtain ⟨a,d⟩ := crossing hj hi eq.symm
    exact ⟨one d,one a⟩
  · have ei : 2*2^i-1+1=2*2^i := by omega
    have ej : 2*2^j-1+1=2*2^j := by omega
    have left := congrArg (fun x : ℕ => x*2^j) ei
    have right := congrArg (fun x : ℕ => x*2^i) ej
    exact Or.inl (Nat.pow_right_injective (by decide : 1<(2:ℕ)) (by nlinarith))

#print axioms affine_term
#print axioms proportional_sites
end CunninghamChain.SameSeedPatterns
