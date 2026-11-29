import HosoyaQuarticFixedEvents
import HosoyaQuarticSignPatterns

/-! Uniform quartic root signs conditional on both cubic fixed-root counts. -/
namespace Arxiv.«2211.10788».QuarticTests
open Finset Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

abbrev Pattern := Fin 5 → Bool
def signTable (v : Bool → Bool → ℝ) : ℝ :=
  (23*v false false + v false true + 2*v true false + 6*v true true)/32

private theorem pattern_table (v : Bool → Bool → ℝ) :
    (∑ s : Pattern, v (quadraticBits s) (quarticBits s)) / 32 = signTable v := by
  let cell (q k : Bool) (s : Pattern) : ℝ :=
    if quadraticBits s=q ∧ quarticBits s=k then v q k else 0
  let size (q k : Bool) : ℕ := if q then (if k then 6 else 2) else (if k then 1 else 23)
  have count (q k : Bool) : (univ.filter (fun s : Pattern => quadraticBits s=q ∧ quarticBits s=k)).card=size q k := by
    cases q <;> cases k <;> decide +kernel
  have weight (q k : Bool) : (∑ s, cell q k s)=(size q k:ℝ)*v q k := by
    simp [cell,←sum_filter,count,nsmul_eq_mul]
  have expand (s : Pattern) : v (quadraticBits s) (quarticBits s)=
      cell false false s + cell false true s + cell true false s + cell true true s := by
    cases h : quadraticBits s <;> cases e : quarticBits s <;> simp [cell,h,e]
  calc
    _ = (∑ s, (cell false false s + cell false true s + cell true false s + cell true true s))/32 := by
      congr 1; exact sum_congr rfl (fun s _ => expand s)
    _ = _ := by simp [sum_add_distrib,weight,signTable,size]

private theorem weighted_patterns (r : Radicals FieldOfTests) (W : Aut FieldOfTests → ℝ)
    (flips : ∀ i : Fin 5, ∃ h : Aut FieldOfTests, (∀ g, W (h*g)=W g) ∧
      (∀ g j, j < i → r.bits (h*g) j=r.bits g j) ∧ (∀ g, r.bits (h*g) i= !(r.bits g i)))
    (T : Pattern → ℝ) :
    (∑ g, W g*T (r.bits g)) = ((∑ g, W g)/32) * ∑ s, T s := by
  have fiber (s : Pattern) : (∑ g, if r.bits g=s then W g else 0)=(∑ g, W g)/32 := by
    apply (eq_div_iff (by norm_num : (32:ℝ)≠0)).mpr
    simpa only [show (2:ℝ)^5=32 by norm_num] using QuarticSigns.sign_pattern_sum r.bits W flips s
  have expand (g : Aut FieldOfTests) : W g*T (r.bits g)=
      ∑ s : Pattern, (if r.bits g=s then W g else 0)*T s := by
    simp [ite_mul]
  calc
    _ = ∑ g, ∑ s : Pattern, (if r.bits g=s then W g else 0)*T s :=
      sum_congr rfl (fun g _ => expand g)
    _ = ∑ s : Pattern, (∑ g, if r.bits g=s then W g else 0)*T s := by
      rw [sum_comm]; simp_rw [sum_mul]
    _ = _ := by simp_rw [fiber]; rw [mul_sum]

/-- The five sign coordinates are uniform for any weight on the two cubic root counts. -/
theorem cubic_weighted_patterns (r : Radicals FieldOfTests) (w : ℕ → ℕ → ℝ) (T : Pattern → ℝ) :
    let F := fun (g : Aut FieldOfTests) t => fixed FieldOfTests (form ℤ t) g
    let W := fun g => w (F g .sourceCubic) (F g .targetCubic)
    (∑ g, W g*T (r.bits g))=((∑ g, W g)/32)*(∑ s,T s) := by
  dsimp only
  let F := fun (g : Aut FieldOfTests) t => fixed FieldOfTests (form ℤ t) g
  let W := fun g => w (F g .sourceCubic) (F g .targetCubic)
  have flips (i : Fin 5) : ∃ h : Aut FieldOfTests, (∀ g, W (h*g)=W g) ∧
      (∀ g j, j < i → r.bits (h*g) j=r.bits g j) ∧ (∀ g, r.bits (h*g) i= !(r.bits g i)) := by
    obtain ⟨h,hs,ht,prior,none⟩ := triangular_witness i
    have step := r.triangular_action h i (fun k hk => all_fixed _ h (prior k hk)) (fixed_none _ h none)
    refine ⟨h,?_,step⟩
    intro g
    exact congrArg₂ w (fixed_left _ h g hs) (fixed_left _ h g ht)
  exact weighted_patterns r W flips T

/-- The two quartic sign tests have the same four weights for every weighting
of the two cubic fixed-root counts. -/
theorem cubic_weighted_quartic_law (w : ℕ → ℕ → ℝ) (v : Bool → Bool → ℝ) :
    let F := fun (g : Aut FieldOfTests) t => fixed FieldOfTests (form ℤ t) g
    let W := fun g => w (F g .sourceCubic) (F g .targetCubic)
    uniform (Aut FieldOfTests) (fun g => W g * v (quadraticEvent (F g)) (quarticEvent (F g))) =
      uniform (Aut FieldOfTests) W * signTable v := by
  dsimp only
  let F := fun (g : Aut FieldOfTests) t => fixed FieldOfTests (form ℤ t) g
  let W := fun g => w (F g .sourceCubic) (F g .targetCubic)
  let T := fun s : Pattern => v (quadraticBits s) (quarticBits s)
  let r := Classical.choice radicals_exist
  have events (g : Aut FieldOfTests) : v (quadraticEvent (F g)) (quarticEvent (F g))=T (r.bits g) := by
    exact congrArg₂ v (sign_events r g).1 (sign_events r g).2
  change (∑ g, W g * v (quadraticEvent (F g)) (quarticEvent (F g)))/_ = ((∑ g, W g)/_)*signTable v
  simp_rw [events]
  rw [cubic_weighted_patterns r w T,←pattern_table]
  dsimp only [T]
  ring

#print axioms cubic_weighted_patterns
#print axioms cubic_weighted_quartic_law
end
end Arxiv.«2211.10788».QuarticTests
