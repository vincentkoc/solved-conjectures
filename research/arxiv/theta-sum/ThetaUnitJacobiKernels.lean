import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Normalized marked counts of three units with prescribed sum one. -/
namespace Arxiv.«2501.03234».ThetaUnitJacobiKernels
open Finset
noncomputable section
variable (R : Type*) [CommRing R] [Fintype R]

def term (f : R → ℂ) (a b : R) : ℂ := by
  classical exact if IsUnit a ∧ IsUnit b ∧ IsUnit (1-a-b) then f a else 0

def sum (f : R → ℂ) : ℂ := ∑ a : R,∑ b : R,term R f a b

def mean (f : R → ℂ) := sum R f/sum R (fun _ => 1)

private theorem sum_ne : sum R (fun _ => 1)≠0 := by
  classical
  let A := (univ : Finset (R×R)).filter (fun z => IsUnit z.1 ∧ IsUnit z.2 ∧ IsUnit (1-z.1-z.2))
  have eq : sum R (fun _ => 1)=(A.card:ℂ) := by
    simp only [sum,←Fintype.sum_prod_type',term,A,card_filter]
    push_cast
    apply sum_congr rfl
    intro z _
    split_ifs <;> norm_num
  have ha : A.Nonempty := ⟨(1,1),by simp [A]⟩
  rw [eq]
  exact_mod_cast ha.card_pos.ne'

theorem one : mean R (fun _ => 1)=1 := div_self (sum_ne R)

variable {R} {S : Type*} [CommRing S] [Fintype S]

private theorem sum_pull [DecidableEq S] (φ : R →+* S) (hs : Function.Surjective φ) (f : S → ℂ) :
    ∑ a : R,f (φ a)=((univ.filter (fun x : R => φ x=0)).card:ℂ)*(∑ b : S,f b) := by
  classical
  have hc (b : S) : (univ.filter (fun x : R => φ x=b)).card=
      (univ.filter (fun x : R => φ x=0)).card := by
    obtain ⟨c,hc⟩ := hs b
    apply card_bij' (fun x _ => x-c) (fun y _ => y+c)
    · intro x hx
      simp [map_sub,hc,(mem_filter.mp hx).2]
    · intro y hy
      simp [map_add,hc,(mem_filter.mp hy).2]
    · intros;simp
    · intros;simp
  have hh := sum_fiberwise_of_maps_to' (g:=φ) (s:=univ) (t:=univ) (fun _ _ => mem_univ _) f
  rw [←hh,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [sum_const,nsmul_eq_mul,hc]

theorem pull (φ : R →+* S) (hs : Function.Surjective φ) (hu : ∀ x : R,IsUnit (φ x) ↔ IsUnit x)
    (f : S → ℂ) : mean R (f ∘ φ)=mean S f := by
  classical
  let k : ℂ := ((univ.filter (fun x : R => φ x=0)).card:ℕ)
  have hk : k≠0 := by
    have h : (univ.filter (fun x : R => φ x=0)).Nonempty := ⟨0,by simp⟩
    dsimp [k]
    exact_mod_cast h.card_pos.ne'
  have hh (F : S → ℂ) : sum R (F ∘ φ)=k*(k*sum S F) := by
    have ht (a b : R) : term R (F ∘ φ) a b=term S F (φ a) (φ b) := by
      simp only [term,←φ.map_one,←map_sub,hu,Function.comp_apply]
    unfold sum
    simp_rw [ht]
    calc _ = ∑ x : R,k*(∑ b : S,term S F (φ x) b) := by
                apply sum_congr rfl
                intro x _
                exact sum_pull φ hs (term S F (φ x))
         _ = k*(k*∑ a : S,∑ b : S,term S F a b) := by
                rw [←mul_sum]
                exact congrArg (k*·) (sum_pull φ hs (fun a : S => ∑ b : S,term S F a b))
  unfold mean
  rw [hh f,show sum R (fun _ => (1:ℂ))=k*(k*sum S (fun _ => 1)) from hh (fun _ => 1)]
  field_simp

theorem equiv (e : R ≃+* S) (f : S → ℂ) : mean R (f ∘ e)=mean S f := by
  apply pull e.toRingHom e.surjective
  intro x
  exact ⟨fun h => by simpa using h.map e.symm.toRingHom,fun h => h.map e.toRingHom⟩

private theorem sum_prod (f : R → ℂ) (g : S → ℂ) :
    sum (R×S) (fun z => f z.1*g z.2)=sum R f*sum S g := by
  classical
  have ht (a b : R) (c d : S) :
      term (R×S) (fun z => f z.1*g z.2) (a,c) (b,d)=term R f a b*term S g c d := by
    simp only [term,Prod.isUnit_iff,Prod.fst_sub,Prod.snd_sub,Prod.fst_one,Prod.snd_one]
    split_ifs <;> first | rfl | exfalso; tauto | simp_all
  simp only [sum,Fintype.sum_prod_type,ht]
  calc _ = ∑ a : R,∑ b : R,∑ c : S,∑ d : S,term R f a b*term S g c d := by
            apply sum_congr rfl
            intro a _
            rw [sum_comm]
       _ = _ := by simp only [←mul_sum,←sum_mul]

theorem prod (f : R → ℂ) (g : S → ℂ) :
    mean (R×S) (fun z => f z.1*g z.2)=mean R f*mean S g := by
  have ht := sum_prod (R:=R) (S:=S) (fun _ => 1) (fun _ => 1)
  simp only [one_mul] at ht
  simp only [mean,sum_prod,ht,div_mul_div_comm]

#print axioms equiv
#print axioms prod
#print axioms one
#print axioms pull
end
end Arxiv.«2501.03234».ThetaUnitJacobiKernels
