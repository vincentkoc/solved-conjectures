import SubprimePrimitiveDescent

/-! The finite maximum of least factors decides whether the original starting gcd is
preserved. A primitive auxiliary orbit reaches (1,1) in at most twice its initial maximum. -/
namespace Arxiv.«1207.5099».DilationBasins

def factorBound : ℕ → ℕ × ℕ → ℕ
  | 0, _ => 0
  | n+1, s => max (s.1+s.2).minFac (factorBound n (divideStep s))

theorem unit_fixed : divideStep (1,1)=(1,1) := by decide

theorem terminate (r : ℕ) {s : ℕ × ℕ} (ha : 0<s.1) (hb : 0<s.2)
    (hc : Nat.Coprime s.1 s.2) (hr : max s.1 s.2 ≤ r) :
    (divideStep^[2*r]) s=(1,1) := by
  induction r generalizing s with
  | zero => omega
  | succ r ih =>
    by_cases eq : s.1=s.2
    · have one : s.2=1 := by simpa [eq,Nat.Coprime] using hc
      have h : s=(1,1) := Prod.ext (eq.trans one) one
      subst s
      exact (show Function.IsFixedPt divideStep (1,1) from unit_fixed).iterate _
    · have h₁ := divide_positive ha hb
      have h₂ := divide_positive h₁.1 h₁.2
      have hM := two_step_descent ha hb eq
      have tail :=  ih h₂.1 h₂.2 (divide_coprime (divide_coprime hc)) (by omega)
      rw [show 2*(r+1)=2*r+2 by omega,Function.iterate_add_apply]
      exact tail

theorem test_of_common {g : ℕ} (hg : 1<g) (k : ℕ) {s : ℕ × ℕ}
    (ha : 0<s.1) (hb : 0<s.2)
    (h₁ : g∣((step^[k]) (dilate g s)).1) (h₂ : g∣((step^[k]) (dilate g s)).2) :
    factorBound k s ≤ g.minFac := by
  induction k generalizing s with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h₁ h₂
    have now := common_before_iterate _ k h₁ h₂
    have ok : (s.1+s.2).minFac ≤ g.minFac := by
      by_contra! bad
      exact dilate_bad hg ha hb bad now.2
    have same := dilate_good hg ha hb ok
    rw [show (s.1,s.2)=s from rfl] at same
    rw [same] at h₁ h₂
    have pos := divide_positive ha hb
    exact max_le ok (ih pos.1 pos.2 h₁ h₂)

theorem iterate_of_test {g : ℕ} (hg : 1<g) (k : ℕ) {s : ℕ × ℕ}
    (ha : 0<s.1) (hb : 0<s.2) (ok : factorBound k s ≤ g.minFac) :
    (step^[k]) (dilate g s)=dilate g ((divideStep^[k]) s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp ok
    have pos := divide_positive ha hb
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
      show step (dilate g s)=dilate g (divideStep s) from dilate_good hg ha hb h₁]
    exact ih pos.1 pos.2 h₂

def threshold (s : ℕ × ℕ) : ℕ := factorBound (2*max s.1 s.2) s

theorem dilation_fixed {g : ℕ} (hg : 1<g) : Function.IsFixedPt step (g,g) := by
  have ok : (1+1 : ℕ).minFac ≤ g.minFac := (Nat.minFac_prime (by omega : g≠1)).two_le
  change step (g,g)=(g,g)
  simpa [unit_fixed,dilate] using dilate_good hg (by decide : 0<1) (by decide : 0<1) ok

theorem basin_iff {g : ℕ} (hg : 1<g) {s : ℕ × ℕ}
    (ha : 0<s.1) (hb : 0<s.2) (hc : Nat.Coprime s.1 s.2) :
    (∃ k : ℕ, (step^[k]) (dilate g s)=(g,g)) ↔ threshold s ≤ g.minFac := by
  let n := 2*max s.1 s.2
  constructor
  · rintro ⟨k,hk⟩
    have later : (step^[k]) ((step^[n]) (dilate g s))=(g,g) := by
      rw [←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,hk]
      exact (dilation_fixed hg).iterate n
    have h := common_before_iterate ((step^[n]) (dilate g s)) k
      (by rw [later]) (by rw [later])
    exact test_of_common hg n ha hb h.1 h.2
  · intro ok
    refine ⟨n,?_⟩
    rw [iterate_of_test hg n ha hb ok, terminate (max s.1 s.2) ha hb hc le_rfl]
    simp [dilate]

#print axioms Arxiv.«1207.5099».DilationBasins.unit_fixed
#print axioms Arxiv.«1207.5099».DilationBasins.terminate
#print axioms Arxiv.«1207.5099».DilationBasins.test_of_common
#print axioms Arxiv.«1207.5099».DilationBasins.iterate_of_test
#print axioms Arxiv.«1207.5099».DilationBasins.dilation_fixed
#print axioms Arxiv.«1207.5099».DilationBasins.basin_iff
end Arxiv.«1207.5099».DilationBasins
