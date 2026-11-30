import Erdos478PoissonCollisionAtoms
import Erdos478CertifiedAlternatingGaps
import Erdos478RelativePrimeShortfalls

/-! A positive observation cell preserves the point-mass estimate.
Its probability may be arbitrarily small. -/
namespace Erdos478.PoissonGaps
open Finset Equiv FrobeniusCounts MulAction
open scoped Classical
noncomputable section

def atomWeight {I : Type*} (Z : I → ℕ) (b : ℕ) (i : I) : ℝ := if Z i=b then 1 else 0

theorem weighted_atom_error {G Y : Type*} [Group G] [Fintype G] [Fintype Y] [DecidableEq Y] [MulAction G Y]
    (N : Subgroup G) [Fintype N] (alt : alternatingGroup Y≤N.map (toPermHom G Y))
    (w : G → ℝ) (wn : ∀ g,0≤w g) (stable : ∀ (n : N) g,w (n.val*g)=w g)
    (pos : 0<uniform G w) (b s : ℕ) (fit : b+2*s+3≤Fintype.card Y) :
    |uniform G (fun g => w g*atomWeight (fixedCount Y) b g)/uniform G w-Real.exp (-1)/b.factorial|≤
      1/((b.factorial:ℝ)*(2*s+1).factorial) := by
  let p : ℝ := Real.exp (-1)/b.factorial
  let e : ℝ := 1/((b.factorial:ℝ)*(2*s+1).factorial)
  let Z : G → ℝ := atomWeight (fixedCount Y) b
  let A (g : G) := uniform N (fun n => Z (n.val*g))
  have bounds (g : G) : p-e≤A g ∧ A g≤p+e := by
    have he : |A g-p|≤e := coset_atom_error N alt g b s fit
    have z := abs_le.mp he
    constructor <;> linarith [z.1,z.2]
  have average : uniform G (fun g => w g*Z g)=uniform G (fun g => w g*A g) := by
    rw [←coset_average N (fun g => w g*Z g)]
    congr 1
    funext g
    simp_rw [stable]
    change uniform N ((w g) • (fun n : N => Z (n.val*g)))=_
    rw [map_smul,smul_eq_mul]
  have lo := uniform_mono fun g => mul_le_mul_of_nonneg_left (bounds g).1 (wn g)
  have hi := uniform_mono fun g => mul_le_mul_of_nonneg_left (bounds g).2 (wn g)
  have const (c : ℝ) : uniform G (fun g => w g*c)=c*uniform G w := by
    rw [show (fun g => w g*c)=c • w by funext g;change _=c*w g;ring,map_smul,smul_eq_mul]
  rw [const] at lo hi
  change |uniform G (fun g => w g*Z g)/uniform G w-p|≤e
  rw [average]
  exact abs_le.mpr ⟨by linarith [(le_div_iff₀ pos).mpr lo],by linarith [(div_le_iff₀ pos).mpr hi]⟩

theorem factorial_error_small (b : ℕ) {ε : ℝ} (pe : 0<ε) :
    ∃ s : ℕ,1/((b.factorial:ℝ)*(2*s+1).factorial)<ε := by
  obtain ⟨s,hs⟩ := exists_nat_gt (1/ε)
  refine ⟨s,?_⟩
  have fac : 2*s+1≤(2*s+1).factorial := Nat.self_le_factorial _
  have bf : 1≤b.factorial := Nat.factorial_pos b
  have h : s≤b.factorial*(2*s+1).factorial := (by omega : s≤(2*s+1).factorial).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have high : 1/ε<((b.factorial:ℝ)*(2*s+1).factorial) := lt_of_lt_of_le hs (by exact_mod_cast h)
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ pe).mp high])
#print axioms weighted_atom_error
#print axioms factorial_error_small
end
end Erdos478.PoissonGaps
