import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic

/-! Pointwise density of the first unit summand relative to a uniform unit. -/
namespace Arxiv.«2501.03234».ThetaFiniteSummandDensity
open Finset
noncomputable section
open scoped Classical
variable (R : Type*) [CommRing R] [Fintype R]

def unitIndicator (a : R) : ℝ := if IsUnit a then 1 else 0
def unitCount : ℝ := ∑ a : R,unitIndicator R a
def completions (u a : R) : ℝ := ∑ b : R,unitIndicator R b*unitIndicator R (u-a-b)
def total (u : R) : ℝ := ∑ a : R,unitIndicator R a*completions R u a
def density (u a : R) : ℝ := unitCount R*completions R u a/total R u

variable {R} {S : Type*} [CommRing S] [Fintype S]
private theorem sums (φ : R →+* S) (hs : Function.Surjective φ) (f : S → ℝ) :
    ∑ a : R,f (φ a)=((univ.filter (fun x : R => φ x=0)).card:ℝ)*(∑ b : S,f b) := by
  have hc (b : S) : (univ.filter (fun x : R => φ x=b)).card=(univ.filter (fun x : R => φ x=0)).card := by
    obtain ⟨c,hc⟩ := hs b
    apply card_bij' (fun x _ => x-c) (fun y _ => y+c)
    · intro x hx;simp [map_sub,hc,(mem_filter.mp hx).2]
    · intro y hy;simp [map_add,hc,(mem_filter.mp hy).2]
    · intros;simp
    · intros;simp
  rw [←sum_fiberwise_of_maps_to' (g:=φ) (s:=univ) (t:=univ) (fun _ _ => mem_univ _) f,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [sum_const,nsmul_eq_mul,hc]

theorem pull (φ : R →+* S) (hs : Function.Surjective φ) (hu : ∀ x : R,IsUnit (φ x) ↔ IsUnit x)
    (u a : R) : density R u a=density S (φ u) (φ a) := by
  let k : ℝ := ((univ.filter (fun x : R => φ x=0)).card:ℕ)
  have hk : k≠0 := by
    have h : (univ.filter (fun x : R => φ x=0)).Nonempty := ⟨0,by simp⟩
    dsimp [k];exact_mod_cast h.card_pos.ne'
  have h₁ (x : R) : unitIndicator R x=unitIndicator S (φ x) := by simp [unitIndicator,hu]
  have hφ : unitCount R=k*unitCount S := by
    simp only [unitCount,h₁];exact sums φ hs _
  have hd (x : R) : completions R u x=k*completions S (φ u) (φ x) := by
    unfold completions
    simp only [h₁,map_sub]
    exact sums φ hs (fun b => unitIndicator S b*unitIndicator S (φ u-φ x-b))
  have hz : total R u=k^2*total S (φ u) := by
    unfold total
    simp only [h₁,hd,mul_left_comm _ k,←mul_sum]
    rw [sums φ hs (fun b => unitIndicator S b*completions S (φ u) b)]
    ring
  rw [density,density,hφ,hd,hz]
  by_cases he : total S (φ u)=0
  · simp [he]
  · field_simp

theorem equiv (e : R ≃+* S) (u a : R) : density R u a=density S (e u) (e a) := by
  apply pull e.toRingHom e.surjective
  intro x
  exact ⟨fun h => by simpa using h.map e.symm.toRingHom,fun h => h.map e.toRingHom⟩

private theorem ind_prod (x : R×S) : unitIndicator (R×S) x=unitIndicator R x.1*unitIndicator S x.2 := by
  simp only [unitIndicator,Prod.isUnit_iff]
  split_ifs <;> simp_all

omit [CommRing R] [CommRing S] in
private theorem separate (f : R → ℝ) (g : S → ℝ) :
    ∑ x : R×S,f x.1*g x.2=(∑ a : R,f a)*(∑ b : S,g b) := by
  simp only [Fintype.sum_prod_type,←mul_sum,←sum_mul]

theorem prod (u a : R×S) :
    density (R×S) u a=density R u.1 a.1*density S u.2 a.2 := by
  have hu : unitCount (R×S)=unitCount R*unitCount S := by
    simp only [unitCount,ind_prod,separate]
  have hc (b : R×S) : completions (R×S) u b=completions R u.1 b.1*completions S u.2 b.2 := by
    unfold completions
    simp only [ind_prod,Prod.fst_sub,Prod.snd_sub,mul_mul_mul_comm (unitIndicator R _) (unitIndicator S _)]
    exact separate (fun c => unitIndicator R c*unitIndicator R (u.1-b.1-c))
      (fun d => unitIndicator S d*unitIndicator S (u.2-b.2-d))
  have hz : total (R×S) u=total R u.1*total S u.2 := by
    unfold total
    simp only [ind_prod,hc,mul_mul_mul_comm (unitIndicator R _) (unitIndicator S _)]
    exact separate (fun c => unitIndicator R c*completions R u.1 c)
      (fun d => unitIndicator S d*completions S u.2 d)
  simp only [density,hu,hc,hz,div_mul_div_comm]
  ring

#print axioms pull
#print axioms equiv
#print axioms prod
end
end Arxiv.«2501.03234».ThetaFiniteSummandDensity
