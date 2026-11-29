import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A finite list of real frequencies can be separated by rational additive weights. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
noncomputable section
open Finset

private theorem avoiding_functional {V : Type*} [AddCommGroup V] [Module ℚ V]
    (s : Finset V) (nz : ∀ v ∈ s, v ≠ 0) :
    ∃ l : V →ₗ[ℚ] ℚ, ∀ v ∈ s, l v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨l,hl⟩ := ih (fun v hv => nz v (mem_insert_of_mem hv))
    obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero ℚ (nz a (mem_insert_self ..))
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset ((insert a s).image (fun v => -l v / g v))
    refine ⟨l + t • g,?_⟩
    intro v hv zero
    change l v+t*g v=0 at zero
    by_cases z : g v=0
    · rw [z,mul_zero,add_zero] at zero
      rcases mem_insert.mp hv with rfl|hs
      · exact hg z
      · exact hl _ hs zero
    · apply ht
      exact mem_image.mpr ⟨v,hv, (div_eq_iff z).mpr (by linarith)⟩

theorem finite_rational_projection {V : Type*} [AddCommGroup V] [Module ℚ V]
    (s : Finset V) : ∃ l : V →ₗ[ℚ] ℚ, Set.InjOn l (s : Set V) := by
  classical
  let diffs := (s.product s).image (fun xy => xy.1-xy.2)
  obtain ⟨l,hl⟩ := avoiding_functional (diffs.erase 0)
    (fun v hv => (Finset.mem_erase.mp hv).1)
  refine ⟨l,?_⟩
  intro a ha b hb h
  by_contra ne
  have ab : a-b ∈ diffs.erase 0 := Finset.mem_erase.mpr ⟨sub_ne_zero.mpr ne,
    Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩⟩
  exact hl _ ab (by rw [map_sub,h,sub_self])

/-- Integer weights preserve sums whenever the three arguments lie in the prescribed set. -/
theorem finite_integer_projection {V : Type*} [AddCommGroup V] [Module ℚ V]
    (s : Finset V) : ∃ w : V → ℤ, Set.InjOn w (s : Set V) ∧
      ∀ x ∈ s, ∀ y ∈ s, x+y ∈ s → w (x+y)=w x+w y := by
  classical
  obtain ⟨l,hl⟩ := finite_rational_projection s
  let D : ℕ := ∏ v ∈ s, (l v).den
  have pos : 0<D := Finset.prod_pos (fun v _ => (l v).den_pos)
  let w (x : V) : ℤ := (l x).num * (D / (l x).den : ℕ)
  have weight (x : V) (hx : x ∈ s) : (w x : ℚ) = (D:ℚ)*l x := by
    have dvd : (l x).den ∣ D := Finset.dvd_prod_of_mem _ hx
    have mul : ((D / (l x).den : ℕ) : ℚ) * ((l x).den:ℚ) = D := by
      exact_mod_cast Nat.div_mul_cancel dvd
    calc
      (w x : ℚ) = (D / (l x).den : ℕ) * ((l x).num : ℚ) := by simp only [w,Int.cast_mul,Int.cast_natCast,mul_comm]
      _ = ((D / (l x).den : ℕ) : ℚ) * ((l x).den:ℚ) * l x := by
        rw [mul_assoc,Rat.den_mul_eq_num]
      _ = _ := congrArg (· * l x) mul
  refine ⟨w,fun x hx y hy eq => hl hx hy ?_,?_⟩
  · exact mul_left_cancel₀ (show (D:ℚ) ≠ 0 by exact_mod_cast pos.ne')
      (by rw [←weight x hx,←weight y hy,eq])
  · intro x hx y hy hz
    exact_mod_cast (show (w (x+y):ℚ)=(w x:ℚ)+(w y:ℚ) by
      rw [weight _ hz,weight _ hx,weight _ hy,map_add,mul_add])

/-- Record the products of positive field elements by sums of nonnegative integer exponents.
Two translations allow negative weights without changing the multiplication identities. -/
theorem positive_frequency_projection {K : Type*} [Field K] (ι : K →+* ℝ)
    (s : Finset K) (pos : ∀ x ∈ s, 0 < ι x) :
    ∃ e t : K → ℕ, Set.InjOn e (s : Set K) ∧ Set.InjOn t (s : Set K) ∧
      ∀ x ∈ s, ∀ y ∈ s, x*y ∈ s → t (x*y) = e x+e y := by
  classical
  let logx := fun x : K => Real.log (ι x)
  let values := s.image logx
  obtain ⟨w,inj,add⟩ := finite_integer_projection values
  have mem {x : K} (hx : x∈s) : logx x ∈ values := Finset.mem_image_of_mem _ hx
  let L : ℕ := ∑ x ∈ s, (w (logx x)).natAbs
  have lower {x : K} (hx : x∈s) : 0 ≤ w (logx x) + (L:ℤ) := by
    have bound : (w (logx x)).natAbs ≤ L := Finset.single_le_sum (f:=fun v => (w (logx v)).natAbs) (fun _ _ => Nat.zero_le _) hx
    have b : |w (logx x)| ≤ (L:ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast bound
    linarith [neg_le_abs (w (logx x))]
  let enc := fun (k : ℕ) (x : K) => (w (logx x) + k*L : ℤ).toNat
  have nat (k : ℕ) (hk : 1 ≤ k) {x : K} (hx : x∈s) :
      (enc k x : ℤ) = w (logx x) + (k:ℤ)*L := by
    apply Int.toNat_of_nonneg
    have h := lower hx
    have hk' : (1:ℤ)≤k := by exact_mod_cast hk
    nlinarith [show (0:ℤ)≤L by exact_mod_cast Nat.zero_le L]
  have one (k : ℕ) (hk : 1≤k) : Set.InjOn (enc k) (s : Set K) := by
    intro a ha b hb eq
    have eq' := congrArg (fun n : ℕ => (n:ℤ)) eq
    rw [nat k hk ha,nat k hk hb] at eq'
    exact ι.injective (Real.log_injOn_pos (pos _ ha) (pos _ hb)
      (inj (mem ha) (mem hb) (add_right_cancel eq')))
  refine ⟨enc 1,enc 2,one 1 le_rfl,one 2 (by decide),?_⟩
  intro x hx y hy hxy
  have logs : logx (x*y) = logx x + logx y := by
    simp only [logx,map_mul,Real.log_mul (pos _ hx).ne' (pos _ hy).ne']
  have h := add _ (mem hx) _ (mem hy) (logs ▸ mem hxy)
  apply Int.ofNat_inj.mp
  push_cast
  rw [nat 2 (by decide) hxy,nat 1 le_rfl hx,nat 1 le_rfl hy,logs,h]
  ring

#print axioms positive_frequency_projection
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
