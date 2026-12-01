import Green7SeedExcursions

/-! Soundness of the finite excursion test on every translated interval. -/

namespace Green7WindowCertificate

open Green7SeedExcursions

def mass (word : ℕ → Bool) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (if word n then 1 else 0) + mass word (n+1) k

theorem mass_add (w : ℕ → Bool) (n k l : ℕ) :
    mass w n (k+l) = mass w n k + mass w (n+k) l := by
  induction k generalizing n with
  | zero => simp [mass]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [mass, ih]
    have e : n+1+k = n+(k+1) := by omega
    rw [e, Nat.add_assoc]

def PrefixBound (w : ℕ → Bool) (n l d cost weight bound : ℕ) : Prop :=
  (∃ t : ℕ, 0 < t ∧ t ≤ l ∧ d+weight*mass w n t ≤ cost*t) ∨
    d+weight*mass w n l ≤ cost*l+bound

theorem extend_prefix {w : ℕ → Bool} {n k d c a b : ℕ}
    (hne : c < d+a*(if w n then 1 else 0))
    (h : PrefixBound w (n+1) k (d+a*(if w n then 1 else 0)-c) c a b) :
    PrefixBound w n (k+1) d c a b := by
  rcases h with ⟨t,ht,hl,he⟩ | he
  · left
    refine ⟨t+1,by omega,by omega,?_⟩
    simp only [mass, Nat.mul_add, Nat.mul_succ] at *
    omega
  · right
    simp only [mass, Nat.mul_add, Nat.mul_succ] at *
    omega

theorem sound {seed w : ℕ → Bool} (hw : Legal seed w) {cost weight bound : ℕ}
    (fuel n d : ℕ) (seen : List ℕ) (hn : seen.Nodup)
    (hs : ∀ x ∈ seen, x<n ∧ w x=true) (hc : check seed cost weight bound fuel n d seen = true)
    (k : ℕ) : PrefixBound w n k d cost weight bound := by
  induction fuel generalizing n d seen k with
  | zero => simp [check] at hc
  | succ fuel ih =>
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hc
    obtain ⟨⟨hd,hzero⟩,hone⟩ := hc
    cases k with
    | zero => exact Or.inr (by simpa [mass] using hd)
    | succ k =>
      let b := if w n then 1 else 0
      by_cases pay : d+weight*b ≤ cost
      · left
        exact ⟨1,by decide,by omega,by simpa [mass,b] using pay⟩
      have hlt : cost < d+weight*b := by omega
      apply extend_prefix hlt
      cases ht : w n with
      | false =>
        have hb : b=0 := by simp [b,ht]
        simp only [ht,Bool.false_eq_true,if_false,mul_zero,add_zero] at *
        apply ih (n+1) (d-cost) seen hn (fun x hx ↦ ⟨by have := (hs x hx).1; omega,(hs x hx).2⟩)
        exact hzero.resolve_left (by simpa only [hb,mul_zero,add_zero] using pay)
      | true =>
        have hb : b=1 := by simp [b,ht]
        have hav := available_of_legal hw hn hs ht
        have hn' : (n::seen).Nodup := List.nodup_cons.mpr
          ⟨fun hmem ↦ (Nat.lt_irrefl n) (hs n hmem).1,hn⟩
        have hs' : ∀ x ∈ n::seen, x<n+1 ∧ w x=true := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl|hmem
          · exact ⟨by omega,ht⟩
          · exact ⟨by have := (hs x hmem).1; omega,(hs x hmem).2⟩
        simp only [ht,if_true,mul_one] at *
        apply ih (n+1) (d+weight-cost) (n::seen) hn' hs'
        apply hone.resolve_left
        rintro (hf|hp)
        · simp [hav] at hf
        · exact pay (by simpa only [hb,mul_one] using hp)

end Green7WindowCertificate
