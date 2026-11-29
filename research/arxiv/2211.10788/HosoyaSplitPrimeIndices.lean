import HosoyaSplitRadicalTests
import Mathlib.FieldTheory.Finite.Basic

/-! Discrete logarithms for the two torus elements at a regular split prime. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open QuinticTests
noncomputable section

variable {p : ℕ} [Fact p.Prime]

structure Logs (p : ℕ) [Fact p.Prime] where
  s : ZMod p
  sq : s^2=5
  g : (ZMod p)ˣ
  spans : ∀ u, u∈Subgroup.zpowers g
  a : ℕ
  b : ℕ
  src : (g:ZMod p)^a=torusValue s false
  tgt : (g:ZMod p)^b=torusValue s true

private theorem small_nonzero {q : ℕ} (pos : 0<q) (lt : q<p) : (q:ZMod p)≠0 := by
  intro h
  exact (Nat.not_dvd_of_pos_of_lt pos lt) ((ZMod.natCast_eq_zero_iff ..).mp h)

private theorem represent {g : (ZMod p)ˣ} (sp : ∀ u, u∈Subgroup.zpowers g)
    {x : ZMod p} (nx : x≠0) : ∃ a : ℕ, (g:ZMod p)^a=x := by
  classical
  let u := Units.mk0 x nx
  obtain ⟨a,_,eq⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp (sp u))
  exact ⟨a,congrArg Units.val eq⟩

theorem exists_logs (large : 11<p) (split : IsSquare (5:ZMod p)) : Nonempty (Logs p) := by
  obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq (5:ZMod p)).mp split
  have h2 : (2:ZMod p)≠0 := by exact_mod_cast small_nonzero (p:=p) (q:=2) (by decide) (by omega)
  have h11 : (11:ZMod p)≠0 := by exact_mod_cast small_nonzero (p:=p) (q:=11) (by decide) large
  have unit (b : Bool) : torusValue s b≠0 := by
    have h22 : (22:ZMod p)≠0 := by simpa only [show (22:ZMod p)=2*11 by norm_num] using mul_ne_zero h2 h11
    have h : torusValue s b*torusValue (-s) b=1 := by
      cases b <;> simp only [torusValue,Bool.false_eq_true,if_true,if_false] <;>
        field_simp <;> ring_nf <;> rw [←hs] <;> norm_num
    exact left_ne_zero_of_mul (ne_zero_of_eq_one h)
  obtain ⟨g,gen⟩ := IsCyclic.exists_generator (α:=(ZMod p)ˣ)
  obtain ⟨a,ha⟩ := represent gen (unit false)
  obtain ⟨b,hb⟩ := represent gen (unit true)
  exact ⟨⟨s,hs.symm,g,gen,a,b,ha,hb⟩⟩

namespace Logs
variable (L : Logs p)

theorem order : orderOf (L.g:ZMod p)=p-1 := by
  rw [orderOf_units,orderOf_eq_card_of_forall_mem_zpowers L.spans,Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient,Nat.totient_prime (Fact.out : p.Prime)]

theorem power_test {d : ℕ} (hd : 0<d) (div : d∣p-1) (t : ℕ) :
    (∃ x : ZMod p, x^d=(L.g:ZMod p)^t) ↔ d∣t := by
  constructor
  · rintro ⟨x,h⟩
    have nx : x≠0 := by rintro rfl; rw [zero_pow hd.ne'] at h; exact (pow_ne_zero _ L.g.ne_zero) h.symm
    obtain ⟨a,rfl⟩ := represent L.spans nx
    rw [←pow_mul] at h
    have hu : L.g^(a*d)=L.g^t := Units.ext h
    have eq := pow_eq_pow_iff_modEq.mp hu
    rw [←orderOf_units,L.order] at eq
    exact (eq.dvd_iff div).mp (dvd_mul_left _ _)
  · rintro ⟨c,rfl⟩
    exact ⟨(L.g:ZMod p)^c,by rw [←pow_mul,Nat.mul_comm c d]⟩

#print axioms order
#print axioms power_test
end Logs
#print axioms exists_logs
end
end Arxiv.«2211.10788».HosoyaSplitDensity
