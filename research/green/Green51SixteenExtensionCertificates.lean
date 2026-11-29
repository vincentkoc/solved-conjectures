import Green51SixteenExtensionMasks
import Green51SixteenAffineCases

/-! # Exact insertion counts for three representatives in dimension eleven -/

open Finset Green50Downsets Green51FourSpace Green51ExtensionBits Green51GolayWitnesses
open Green51SixteenSites Green51SixteenCases Green51TenDimensions
namespace Green51SixteenCertificates
local notation "V" => Cube 11

private def remaining (bad : ℕ) : Finset (Fin 2048) := univ.filter (fun i => bad.testBit i.val≠true)

private theorem physical_count (a : List ℕ) (A : Finset V) (repr : sites a=A)
    (nd : (a.map (decode 11)).Nodup) (lo : a.all (fun v => decide (v<2^11))=true)
    (size : A.card=16) (safe : ¬∃p,FlatAt A p) (bad : ℕ) (hbad : bits (excluded a)=bad) :
    (extensions A).card=(remaining bad).card := by
  subst A
  have low (v) (hv : v∈a) : v<2^11 := of_decide_eq_true (List.all_eq_true.mp lo v hv)
  rw [count_extensions a nd low (by omega) safe]
  change (remaining (bits (excluded a))).card=(remaining bad).card
  rw [hbad]

section
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

private def firstForbidden : ℕ :=
  2^2048-1-bits [427,437,461,467,667,694,718,739,
    797,814,854,869,1167,1212,1242,1257,
    1303,1338,1372,1393,1575,1593,1644,1650,
    1932,1938,1953,1983]

theorem first_count : (extensions firstSeed).card=28 := by
  have bad : bits (excluded (units ++ firstExtra))=firstForbidden := by decide +kernel
  have total : (remaining firstForbidden).card=28 := by decide +kernel
  exact (physical_count (units ++ firstExtra) firstSeed (by decide +kernel)
    (by decide +kernel) (by decide +kernel) first_type.1 first_type.2.1 _ bad).trans total

private def secondForbidden : ℕ :=
  2^2048-1-bits [683,685,715,717,819,821,851,853,
    1210,1212,1242,1244,1339,1341,1371,1373,
    1575,1598,1607,1630,1643,1645,1650,1652,
    1930,1932,1939,1941,1958,1983,1990,2015]

theorem second_count : (extensions secondSeed).card=32 := by
  have bad : bits (excluded (units ++ secondExtra))=secondForbidden := by decide +kernel
  have total : (remaining secondForbidden).card=32 := by decide +kernel
  exact (physical_count (units ++ secondExtra) secondSeed (by decide +kernel)
    (by decide +kernel) (by decide +kernel) second_type.1 second_type.2.1 _ bad).trans total
end

theorem third_count : (extensions Green51SixteenMaximal.seed).card=0 := by
  classical
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨fresh,safe⟩ := (mem_filter.mp hx).2
  have eq := Green51SixteenMaximal.maximal (subset_insert x _) safe
  exact fresh (eq ▸ mem_insert_self x Green51SixteenMaximal.seed)

end Green51SixteenCertificates
#print axioms Green51SixteenCertificates.first_count
#print axioms Green51SixteenCertificates.second_count
#print axioms Green51SixteenCertificates.third_count
