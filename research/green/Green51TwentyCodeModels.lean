import Green51RelationTables
import Green51SystematicChecks

/-! # Systematic twenty-column presentations of the full-length even codes -/

open Finset Green50Downsets Green50Sharp Green51SimplexSection
  Green51SystematicChecks Green51TenDimensions
open Green51PairedTypes (directions)
open scoped Pointwise
namespace Green51TwentyCodeModels
local notation "F" => ZMod 2
local notation "V" => Cube 12

def units : List ℕ := [0,1,2,4,8,16,32,64,128,256,512,1024,2048]
def extra : Fin 21 → List ℕ := ![[2266,2229,2841,1142,918,874,885],
  [2841,3448,3489,718,1326,1490,1485],
  [858,821,1529,2710,3446,3466,3477],
  [3798,3769,3544,695,1367,1451,1460],
  [3532,3700,3349,634,1434,1382,1401],
  [2229,3704,3353,630,1430,1386,1397],
  [3425,2829,1625,2358,3798,3626,3637],
  [1141,2829,441,3798,2358,2506,2517],
  [3199,869,3801,2358,4064,2506,2517],
  [1965,1438,2769,2390,4064,2474,2485],
  [3185,437,2447,2857,3366,3802,3749],
  [3125,3556,2447,2781,3282,3886,3921],
  [2021,1363,3453,1930,2484,3660,4019],
  [683,948,1372,1319,2361,1733,1850],
  [1270,843,1443,1496,2502,1594,1989],
  [2199,948,1372,1319,2361,1733,1850],
  [753,843,1443,1496,2502,1594,1989],
  [3251,3903,2544,2443,1429,2665,2966],
  [2702,615,760,1227,2261,1833,1750],
  [1622,3775,2294,3781,731,3367,3288],
  [501,2499,3706,3765,1737,2361,3782]]
def site (k : Fin 21) (j : Fin 20) : V := point 12 ((units ++ extra k).getD j.val 0)
def labelSet (k : Fin 21) : Finset V := univ.image (site k)

/-- The thirteen reference columns determine the coefficients below the last seven bits. -/
def generator (k : Fin 21) (i : ℕ) : ℕ :=
  let v := (extra k).getD i 0
  2^(13+i) + 2*v + (1+bitCount v 12)%2

def combine (k : Fin 21) (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => (if x.testBit m then generator k m else 0) ^^^ combine k x m

def row (k : Fin 21) (u : Fin 128) : ℕ := combine k u.val 7

theorem decode_injective {n x y : ℕ} (hx : x < 2^n) (hy : y < 2^n)
    (eq : point n x = point n y) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases h : j<n
  · have v := congrFun eq (⟨j,h⟩:Fin n)
    by_cases a:x.testBit j <;> by_cases b:y.testBit j <;> simp_all [point]
  · have bound := Nat.pow_le_pow_right (by decide : 0<2) (show n≤j by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx bound),Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy bound)]

theorem support_inclusion {n x y : ℕ} (bound : x<2^n) :
    supp (point n x) ⊆ supp (point n y) ↔ x &&& y = x := by
  constructor
  · intro sub
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_land]
    by_cases h : j<n
    · by_cases a : x.testBit j
      · have hit : (⟨j,h⟩:Fin n) ∈ supp (point n x) := by simp [supp,point,a]
        have b := sub hit
        simp [supp,point] at b
        simp [a,b]
      · simp [a]
    · have bound' := Nat.pow_le_pow_right (by decide : 0<2) (show n≤j by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le bound bound')]
      rfl
  · intro eq j hj
    have same := congrArg (fun w : ℕ => w.testBit j.val) eq
    rw [Nat.testBit_land] at same
    by_cases a:x.testBit j.val <;> by_cases b:y.testBit j.val <;> simp_all [supp,point]

private theorem mask_data (k : Fin 21) :
    (units ++ extra k).length = 20 ∧
    (∀ i : Fin 20, (units ++ extra k).getD i.val 0 < 2^12) ∧
    Function.Injective (fun i : Fin 20 => (units ++ extra k).getD i.val 0) ∧
    test 12 0 0 (extra k) = true := by
  fin_cases k <;> decide +kernel

theorem injective_site (k : Fin 21) : Function.Injective (site k) := by
  intro i j eq
  obtain ⟨_,bounds,inj,_⟩ := mask_data k
  exact inj (decode_injective (bounds i) (bounds j) eq)

private theorem first_sites (k : Fin 21) : site k 0 = 0 ∧
    (∀ i : Fin 12, site k ⟨i.val+1,by omega⟩ = Pi.single i 1) := by
  fin_cases k <;> decide +kernel

private theorem site_subset (k : Fin 21) : labelSet k ⊆ rows 12 units ∪ rows 12 (extra k) := by
  rintro _ h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  let l := units ++ extra k
  have sz : l.length=20 := (mask_data k).1
  have lt : i.val<l.length := by omega
  have hm : l.getD i.val 0 ∈ l := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
    exact List.getElem_mem lt
  rcases List.mem_append.mp hm with left|right
  · exact mem_union_left _ ((mem_rows _).mpr ⟨_,left,rfl⟩)
  · exact mem_union_right _ ((mem_rows _).mpr ⟨_,right,rfl⟩)

private theorem unit_weight :
    units.all (fun v => decide ((supp (point 12 v)).card ≤ 1)) = true := by
  decide +kernel

theorem no_linear (k : Fin 21) : ¬FlatAt (labelSet k) 0 := by
  have inj := injective_site k
  have ok := (mask_data k).2.2.2
  have sz : (labelSet k).card=20 := by simp [labelSet,card_image_of_injective _ inj]
  intro flat
  obtain ⟨T,sub,size,z⟩ := (Green51SparseDimensions.linear_three_iff _ (by omega : 5≤(labelSet k).card)).mp ((flat_zero _).mp flat)
  exact no_short_sum _ _ _ unit_weight ok T (sub.trans (site_subset k)) size z

private theorem full_directions (A : Finset V) (oz : 0 ∈ A)
    (axes : ∀ i : Fin 12, Pi.single i (1:F) ∈ A) : directions A = ⊤ := by
  apply top_unique
  rw [←(Pi.basisFun F (Fin 12)).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  rw [Pi.basisFun_apply]
  exact Submodule.subset_span (show Pi.single i (1:F) ∈ A + A from
    by simpa only [add_zero] using add_mem_add (axes i) oz)

theorem rank (k : Fin 21) : Module.finrank F (directions (labelSet k))=12 := by
  obtain ⟨zero,axes⟩ := first_sites k
  have oz : 0 ∈ labelSet k := zero ▸ mem_image_of_mem (site k) (mem_univ 0)
  have ax (i : Fin 12) : Pi.single i (1:F) ∈ labelSet k :=
    (axes i) ▸ mem_image_of_mem (site k) (mem_univ _)
  rw [full_directions (labelSet k) oz ax,finrank_top]
  simp [Cube]

end Green51TwentyCodeModels
#print axioms Green51TwentyCodeModels.support_inclusion
#print axioms Green51TwentyCodeModels.no_linear
#print axioms Green51TwentyCodeModels.rank
#print axioms Green51TwentyCodeModels.decode_injective
#print axioms Green51TwentyCodeModels.injective_site
