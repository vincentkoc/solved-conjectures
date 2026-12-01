import Green7WindowCertificate

/-! Restart the certificate after every prefix which pays its own density budget. -/

namespace Green7CertifiedWindowBound

open Green7WindowCertificate Green7SeedExcursions

def shift (w : ℕ → Bool) (s : ℕ) (i : ℕ) : Bool := w (s+i)

theorem shift_legal {seed w : ℕ → Bool} (h : Legal seed w) (s : ℕ) :
    Legal seed (shift w s) := by
  intro n hn i j hi hj hwi hwj si sj
  have ei : s+n-(s+i)=n-i := by omega
  have ej : s+n-(s+j)=n-j := by omega
  have h' := h (s+n) hn (s+i) (s+j) (by omega) (by omega) hwi hwj (ei ▸ si) (ej ▸ sj)
  omega

theorem mass_shift (w : ℕ → Bool) (s n l : ℕ) : mass (shift w s) n l = mass w (s+n) l := by
  induction l generalizing n with
  | zero => rfl
  | succ l ih =>
    simp only [mass,shift,ih,Nat.add_assoc]
    rfl

theorem window_bound {seed : ℕ → Bool} {c a B f : ℕ} (hc : check seed c a B f 0 0 [] = true)
    {w : ℕ → Bool} (hw : Legal seed w) (n l : ℕ) : a*mass w n l ≤ c*l+B := by
  induction l using Nat.strong_induction_on generalizing n with
  | h l ih =>
    have hrun := sound (shift_legal hw n) f 0 0 [] (by simp) (by simp) hc l
    unfold PrefixBound at hrun
    simp only [zero_add,mass_shift,add_zero] at hrun
    rcases hrun with ⟨t,ht,hle,he⟩|ok
    · have tail := ih (l-t) (by omega) (n+t)
      have split : t+(l-t)=l := by omega
      have cnt := mass_add w n t (l-t)
      rw [split] at cnt
      have total := Nat.add_le_add he tail
      rw [← Nat.mul_add,← cnt] at total
      calc
        _ ≤ c*t+(c*(l-t)+B) := total
        _ = _ := by rw [← Nat.add_assoc,← Nat.mul_add,split]
    · exact ok

end Green7CertifiedWindowBound
