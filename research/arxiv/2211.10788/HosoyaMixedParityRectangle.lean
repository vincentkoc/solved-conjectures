import Mathlib

/-! The two possible parity rows survive both radical orders only when the shorter order is even. -/

namespace Arxiv.«2211.10788».HosoyaRadicalDegrees
open Finset
open scoped Classical
noncomputable section

private def twiceSlot {h : ℕ} (hp : 0 < h) (u : Fin 2) : Fin (2*h) :=
  ⟨h*u.val,by nlinarith only [Nat.mul_lt_mul_of_pos_left u.isLt hp]⟩

private theorem slot_injective {h : ℕ} (hp : 0 < h) : Function.Injective (twiceSlot hp) := by
  intro x y eq
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left hp (congrArg Fin.val eq))

/-- The arbitrary parity predicate allows the cyclotomic square tests to be inserted afterwards. -/
theorem rectangular_parity_count {m i : ℕ} (mp : 0 < m) (ip : 0 < i) (test : ℕ → ℕ → Prop) :
    (univ.filter (fun p : Fin (2*m) × Fin i => ∃ a b : ℕ,
      p.1.val=m*a ∧ 2*p.2.val=i*b ∧ test a b)).card =
      if Even i then (univ.filter (fun s : Fin 2 × Fin 2 => test s.1.val s.2.val)).card
      else (univ.filter (fun a : Fin 2 => test a.val 0)).card := by
  have small {n : ℕ} (hn : 0 < n) {x t : ℕ} (lim : x < 2*n) (eq : x=n*t) : t < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left n h
    nlinarith only [this,lim,eq]
  by_cases ev : Even i
  · rw [if_pos ev]
    obtain ⟨h,eh⟩ := ev
    have ih : i=2*h := by omega
    clear eh
    subst i
    have hp : 0 < h := by omega
    let e := Prod.map (twiceSlot mp) (twiceSlot hp)
    let G := univ.filter (fun s : Fin 2 × Fin 2 => test s.1.val s.2.val)
    have same : G.image e = univ.filter (fun p : Fin (2*m) × Fin (2*h) => ∃ a b : ℕ,
        p.1.val=m*a ∧ 2*p.2.val=(2*h)*b ∧ test a b) := by
      ext p
      simp only [G,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨⟨a,b⟩,t,rfl⟩
        exact ⟨a.val,b.val,rfl,by change 2*(h*b.val)=(2*h)*b.val;ring,t⟩
      · rintro ⟨a,b,ha,hb,t⟩
        have eqb : p.2.val=h*b := by nlinarith only [hb]
        exact ⟨(⟨a,small mp p.1.isLt ha⟩,⟨b,small hp p.2.isLt eqb⟩),t,
          Prod.ext (Fin.ext ha.symm) (Fin.ext eqb.symm)⟩
    rw [←same,card_image_of_injective _ ((slot_injective mp).prodMap (slot_injective hp))]
  · rw [if_neg ev]
    let e (a : Fin 2) : Fin (2*m) × Fin i := (twiceSlot mp a,⟨0,ip⟩)
    let G := univ.filter (fun a : Fin 2 => test a.val 0)
    have same : G.image e = univ.filter (fun p : Fin (2*m) × Fin i => ∃ a b : ℕ,
        p.1.val=m*a ∧ 2*p.2.val=i*b ∧ test a b) := by
      ext p
      simp only [G,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨a,t,rfl⟩
        exact ⟨a.val,0,rfl,by simp [e],t⟩
      · rintro ⟨a,b,ha,hb,t⟩
        have bl : b < 2 := small ip (by have := p.2.isLt;omega) hb
        have zero : b=0 := by
          by_contra h
          have eq : b=1 := by omega
          rw [eq,mul_one] at hb
          exact ev ⟨p.2.val,by omega⟩
        subst b
        have zp : p.2.val=0 := by simpa using hb
        exact ⟨⟨a,small mp p.1.isLt ha⟩,t,Prod.ext (Fin.ext ha.symm) (Fin.ext zp.symm)⟩
    have inj : Function.Injective e := fun _ _ eq => slot_injective mp (congrArg Prod.fst eq)
    rw [←same,card_image_of_injective _ inj]

end
end Arxiv.«2211.10788».HosoyaRadicalDegrees

#print axioms Arxiv.«2211.10788».HosoyaRadicalDegrees.rectangular_parity_count
