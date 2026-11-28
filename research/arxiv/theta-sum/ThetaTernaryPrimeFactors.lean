import ThetaUnitJacobiKernels
import ThetaTernaryLocalLaw
import ThetaTernarySquarefreeRows

/-! Reduction to the radical and the value of each prime Euler factor. -/
namespace Arxiv.«2501.03234».ThetaTernaryPrimeFactors
open Finset ThetaUnitJacobiKernels UniqueFactorizationMonoid
noncomputable section

theorem reflects {M d : ℕ} [NeZero M] (hd : d∣M) (hr : radical M∣d) (x : ZMod M) :
    IsUnit (ZMod.castHom hd (ZMod d) x) ↔ IsUnit x := by
  constructor
  · intro hx
    rw [←ZMod.natCast_zmod_val x,ZMod.isUnit_iff_coprime]
    apply Nat.coprime_of_dvd
    intro q hq hv hM
    have hqM : q∣radical M := by
      rw [Nat.radical_eq_prod_primeFactors]
      exact dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq,hM,NeZero.ne _⟩)
    have hqd := hqM.trans hr
    have hxn : x.val.Coprime d := by
      rwa [←ZMod.natCast_zmod_val x,map_natCast,ZMod.isUnit_iff_coprime] at hx
    exact (Nat.Prime.not_dvd_one hq) (Nat.dvd_gcd hv hqd |>.trans (by simp [hxn.gcd_eq_one]))
  · intro h
    exact h.map (ZMod.castHom hd (ZMod d))

theorem reduce {M d : ℕ} [NeZero M] [NeZero d] (hd : d∣M) (hr : radical M∣d)
    (f : ZMod d → ℂ) :
    mean (ZMod M) (f ∘ ZMod.castHom hd (ZMod d))=mean (ZMod d) f :=
  pull _ (ZMod.castHom_surjective hd) (reflects hd hr) _

theorem prime_sum (q : ℕ) [Fact q.Prime] (f : ZMod q → ℂ) :
    ThetaUnitJacobiKernels.sum (ZMod q) f=ThetaTernaryLocalLaw.weighted q 1 f := by
  classical
  unfold ThetaUnitJacobiKernels.sum ThetaTernaryLocalLaw.weighted
  have hs (a : ZMod q) (ha : a≠0) : ∑ b : ZMod q,term (ZMod q) f a b=
      f a*((ThetaTernaryLocalLaw.choices q 1 a).card:ℂ) := by
    simp only [term,isUnit_iff_ne_zero,ThetaTernaryLocalLaw.choices,card_filter]
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    split_ifs <;> simp_all
  rw [←sum_erase_add (s:=univ) (a:=0) (fun a : ZMod q => ∑ b : ZMod q,term (ZMod q) f a b)
    (mem_univ _)]
  simp only [term,not_isUnit_zero,false_and,ite_false,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro a ha
  exact hs a (mem_erase.mp ha).1

theorem prime (q : ℕ) [Fact q.Prime] (χ : DirichletCharacter ℂ q) (hχ : χ≠1) :
    mean (ZMod q) χ=1/((q:ℂ)^2-3*q+3) := by
  rw [mean,prime_sum,prime_sum,ThetaTernaryLocalLaw.character_mean q one_ne_zero χ hχ,map_one]

theorem coprime {a b : ℕ} [NeZero a] [NeZero b] (hab : a.Coprime b) (f : ZMod a → ℂ) :
    mean (ZMod (a*b)) (f ∘ ZMod.castHom (dvd_mul_right a b) (ZMod a))=mean (ZMod a) f := by
  let e := ZMod.chineseRemainder hab
  let g : ZMod a × ZMod b → ℂ := fun z => f z.1
  have hF : g ∘ e=f ∘ ZMod.castHom (dvd_mul_right a b) (ZMod a) := by
    funext x
    rw [←ZMod.natCast_zmod_val x]
    simp only [g,Function.comp_apply,map_natCast,Prod.fst_natCast]
  rw [←hF,equiv e g]
  have hp := ThetaUnitJacobiKernels.prod f (fun _ : ZMod b => (1:ℂ))
  simpa only [mul_one,ThetaUnitJacobiKernels.one,g] using hp

private theorem split_level {r d : ℕ} [NeZero r] [NeZero d] (hd : d∣r) (hs : Squarefree r)
    (f : ZMod d → ℂ) : mean (ZMod r) (f ∘ ZMod.castHom hd (ZMod d))=mean (ZMod d) f := by
  obtain ⟨b,rfl⟩ := hd
  let : NeZero b := ⟨fun h => NeZero.ne (d*b) (by simp [h])⟩
  exact coprime (Nat.coprime_of_squarefree_mul hs) f

theorem project {M d : ℕ} [NeZero M] [NeZero d] (hd : d∣M) (hs : Squarefree d) (f : ZMod d → ℂ) :
    mean (ZMod M) (f ∘ ZMod.castHom hd (ZMod d))=mean (ZMod d) f := by
  let r := radical M
  let : NeZero r := ⟨radical_ne_zero⟩
  have hr : r∣M := radical_dvd_self
  have hdr : d∣r := (dvd_radical_iff hs.isRadical (NeZero.ne M)).mpr hd
  let F := f ∘ ZMod.castHom hdr (ZMod d)
  have hF : F ∘ ZMod.castHom hr (ZMod r)=f ∘ ZMod.castHom hd (ZMod d) := by
    funext x
    simp only [F,Function.comp_apply,←RingHom.comp_apply,ZMod.castHom_comp]
  rw [←hF,reduce hr (dvd_refl _) F]
  exact split_level hdr squarefree_radical f

#print axioms project
#print axioms reflects
#print axioms reduce
#print axioms prime
end
end Arxiv.«2501.03234».ThetaTernaryPrimeFactors
