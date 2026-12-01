import HosoyaNormPowerCylinders

/-! Intersecting a dyadic residue cylinder with a parity class replaces
its depth by a maximum, or by the difference of two nested cylinders. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction Erdos478.FrobeniusCounts Finset
open scoped Classical
noncomputable section

abbrev D {n : ℕ} (j : ℕ) (x : ZMod n) := dividesAxis (2^j) x
abbrev U {n : ℕ} (j : ℕ) (u : (ZMod n)ˣ) := identityAxis (2^j) u

def zMass (j : ℕ) : ℝ := 1/(2:ℝ)^j
def uMass (j : ℕ) : ℝ := 1/((2^j).totient:ℝ)

theorem depth_inter {q m a b : ℕ} : q^max a b∣m ↔ q^a∣m ∧ q^b∣m := by
  constructor
  · intro h
    exact ⟨(pow_dvd_pow q (le_max_left ..)).trans h,(pow_dvd_pow q (le_max_right ..)).trans h⟩
  · rintro ⟨x,y⟩
    rcases le_total a b with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]

theorem mod_inter {q m v a b : ℕ} :
    m ≡ v [MOD q^max a b] ↔ m ≡ v [MOD q^a] ∧ m ≡ v [MOD q^b] := by
  constructor
  · intro h
    exact ⟨h.of_dvd (pow_dvd_pow q (le_max_left ..)),h.of_dvd (pow_dvd_pow q (le_max_right ..))⟩
  · rintro ⟨x,y⟩
    rcases le_total a b with h|h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]

theorem multiply_D {n : ℕ} (a b : ℕ) (x : ZMod n) : D a x*D b x=D (max a b) x := by
  simp only [D,dividesAxis,depth_inter]
  split_ifs <;> simp_all

theorem multiply_U {n : ℕ} (a b : ℕ) (u : (ZMod n)ˣ) : U a u*U b u=U (max a b) u := by
  simp only [U,identityAxis,mod_inter]
  split_ifs <;> simp_all

def part (yes : Bool) (small big : ℝ) : ℝ := if yes then small else big-small
def axis (yes : Bool) {n : ℕ} (x : ZMod n) := part yes (D 1 x) 1
def slopeRow (yes : Bool) {n : ℕ} (u : (ZMod n)ˣ) := part yes (U 2 u) 1

theorem branch_mean {T : Type*} [Fintype T] (a b : T → ℝ) (yes : Bool) :
    uniform T (fun x => part yes (a x) (b x))=part yes (uniform T a) (uniform T b) := by
  cases yes
  · exact (uniform T).map_sub b a
  · rfl

theorem translation_branch {N j : ℕ} (le : j≤N) (big : 1≤N) (b : Bool) :
    uniform (ZMod (2^N)) (fun x => axis b x*D j x)=part b (zMass (max 1 j)) (zMass j) := by
  have eq (x : ZMod (2^N)) : axis b x*D j x=part b (D (max 1 j) x) (D j x) := by
    rw [←multiply_D]
    cases b <;> simp [axis,part,sub_mul]
  simp_rw [eq]
  rw [branch_mean,translation_mean (pow_dvd_pow 2 (max_le big le)),translation_mean (pow_dvd_pow 2 le)]
  simp [zMass]

theorem slope_branch {N j : ℕ} (le : j≤N) (big : 2≤N) (b : Bool) :
    uniform (ZMod (2^N))ˣ (fun u => slopeRow b u*U j u)=part b (uMass (max 2 j)) (uMass j) := by
  have eq (u : (ZMod (2^N))ˣ) : slopeRow b u*U j u=part b (U (max 2 j) u) (U j u) := by
    rw [←multiply_U]
    cases b <;> simp [slopeRow,part,sub_mul]
  simp_rw [eq]
  rw [branch_mean,slope_mean (pow_dvd_pow 2 (max_le big le)),slope_mean (pow_dvd_pow 2 le)]
  rfl

#print axioms translation_branch
#print axioms slope_branch
end
end Arxiv.«2211.10788».NormEuler
