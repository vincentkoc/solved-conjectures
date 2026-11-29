import HosoyaBadPrimeModulus
import HosoyaPolynomialAbsenceLimits
import Erdos478SimultaneousModularWitness

/-! The fixed-point test on a single finite Galois group checks all
good primes at once. Necessity uses the unconditional prime mean; the
converse uses an actual Frobenius lift at each good prime. -/
namespace Arxiv.«2211.10788».PrimeFibre
open Polynomial Finset Filter Erdos478 Erdos478.FrobeniusCounts Erdos478.CollisionLaw
open Erdos478.RootMoments RootObstruction
open scoped Classical Topology
noncomputable section

def coversRoots (f : ℤ[X]) : Prop :=
  ∀ g : Aut (SplittingDensity.SplitField f), 0 < fixed (SplittingDensity.SplitField f) f g

theorem group_cover_of_roots {f : ℤ[X]} (hm : f.Monic) (hd : 0 < f.natDegree)
    (hs : (f.map (Int.castRingHom ℚ)).Separable) (roots : PrimeIntersective f) : coversRoots f := by
  let K := SplittingDensity.SplitField f
  let : Normal ℚ K := SplittingField.instNormal (f.map (Int.castRingHom ℚ))
  let w (v : Unit → ℕ) : ℝ := if v ()=0 then 1 else 0
  have mean := observable_mean mertensAverage (fun _ : Unit => f) K
    (fun _ => ⟨⟨hm,hd,hs⟩,single_normal_split f⟩) w
  have z : Tendsto (fun X => mertensAverage.avg X (absence f)) atTop (𝓝 0) := by
    apply mean_of_change mertensAverage (b:=0) 0
    · intro p _ pp
      obtain ⟨a,_,eq⟩ := roots p pp.pos
      have nz : primeRoots f p ≠ 0 := by
        intro none
        apply (primeRoots_zero pp f).mp none (a:ZMod p)
        rw [eval₂_at_intCast]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr eq
      simp [absence,nz]
    · simp
  have eq : uniform (Aut K) (fun g => if fixed K f g=0 then (1:ℝ) else 0)=0 :=
    tendsto_nhds_unique mean z
  change ∀ g : Aut K, 0 < fixed K f g
  intro g
  apply Nat.pos_of_ne_zero
  intro ng
  have sum : (∑ σ : Aut K, if fixed K f σ=0 then (1:ℝ) else 0)=0 :=
    (div_eq_zero_iff.mp eq).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have each := Finset.sum_eq_zero_iff_of_nonneg (s:=Finset.univ)
    (f:=fun σ : Aut K => if fixed K f σ=0 then (1:ℝ) else 0) (by intros;positivity)
  have contradiction := each.mp sum g (mem_univ _)
  simp [ng] at contradiction

theorem unit_root_of_group_cover {f : ℤ[X]} (hm : f.Monic) (hd : 0 < f.natDegree)
    (hs : (f.map (Int.castRingHom ℚ)).Separable) (cover : coversRoots f)
    {p : ℕ} (pr : p.Prime) (good : ¬p ∣ badModulus f) : UnitRoot f p := by
  let K := SplittingDensity.SplitField f
  let : Normal ℚ K := SplittingField.instNormal (f.map (Int.castRingHom ℚ))
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨g,realizes⟩ := LocalWitness.simultaneous_witness K p
  have reg := LocalWitness.separable_of_regular (f:=f) hd.ne' p
    (fun dv => good (dvd_mul_of_dvd_left dv _))
  have sep : (f.map (Int.castRingHom K)).Separable := map_through_rat K f ▸ hs.map
  have actual := realizes f hm sep (single_normal_split f) reg
  have pos : 0 < primeRoots f p := actual ▸ cover g
  apply lift_regular_residue pr good
  by_contra! none
  exact pos.ne' ((primeRoots_zero pr f).mpr none)

theorem finite_unit_test {f : ℤ[X]} (hm : f.Monic) (hd : 0 < f.natDegree)
    (hs : (f.map (Int.castRingHom ℚ)).Separable) (c : f.eval 0 ≠ 0) :
    PrimeIntersective f ↔ coversRoots f ∧ UnitRoot f ((badModulus f)^3) := by
  have localTest := bezout_local_test (badModulus_pos hs c) (badModulus_bezout hd)
  exact ⟨fun all => ⟨group_cover_of_roots hm hd hs all,(localTest.mp all).1⟩,
    fun ⟨cover,root⟩ => localTest.mpr ⟨root,fun _ pp good => unit_root_of_group_cover hm hd hs cover pp good⟩⟩

#print axioms group_cover_of_roots
#print axioms unit_root_of_group_cover
#print axioms finite_unit_test
end
end Arxiv.«2211.10788».PrimeFibre
