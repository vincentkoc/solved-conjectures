import Green33DilatedChains
import Green33DilatedSingularEnergy
import Green33DilatedPeakTradeoff
import Green33DilatedShiftFrequencies

/-! A cubic-root lower bound for the squared deficit of ordinary cyclic
two-bases whose size is one modulo three. -/
namespace Green33DilatedProfile
open Finset
open scoped Pointwise Classical

/-- The same cubic-root gap works in every finite abelian group in
which doubling has at most two and tripling at most three preimages. -/
theorem bounded_fiber_cubic_deficit :
    ∃ K:ℕ, ∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      (∀ t:G,(univ.filter (fun y:G=>y+y=t)).card≤2) →
      (∀ t:G,(univ.filter (fun y:G=>y+y+y=t)).card≤3) →
      ∀ D:Finset G, K≤D.card → D+D=univ → D.card%3=1 →
      D.card≤10000*(D.card^2-2*Fintype.card G+6)^3 := by
  obtain ⟨K,reflect⟩:=Green33AbelianDefect.reflection_uniform
  refine ⟨K,?_⟩
  intro G _ _ _ two three D big full size
  let H:=D.card^2-2*Fintype.card G
  have bd:D.card^2≤2*Fintype.card G+H:=by dsimp [H];omega
  by_cases large:128*(H+6)≤D.card
  · obtain ⟨c,stable⟩:=reflect H _ D (by omega) full (by simpa using bd)
    let k:ℝ:=D.card
    let d:ℝ:=(H:ℝ)+6
    let a (z:G):=|(dilated D z:ℝ)-2|
    have kp:0<k:=by
      have h:0<D.card:=by omega
      dsimp [k];exact_mod_cast h
    have dp:1≤d:=by dsimp [d];linarith only [Nat.cast_nonneg (α:=ℝ) H]
    have largeR:128*d≤k:=by dsimp [k,d];exact_mod_cast large
    have ⟨mass,energy,pairs⟩:=singular_energy_of_fibers two D c stable full H bd size
    have upper (z:G):4*a z≤3*k:=by
      have b:3*(dilated D z:ℝ)≤2*k+2*(H:ℝ)+13:=by
        dsimp [k];exact_mod_cast chain_cap_of_fibers two three D c z stable full H bd
      have h0:0≤(dilated D z:ℝ):=by positivity
      dsimp only [d] at largeR
      dsimp only [a]
      rcases le_total 2 (dilated D z:ℝ) with le|le
      · rw [abs_of_nonneg (sub_nonneg.mpr le)]
        linarith only [b,largeR,Nat.cast_nonneg (α:=ℝ) H]
      · rw [abs_of_nonpos (sub_nonpos.mpr le)]
        linarith only [largeR,h0,Nat.cast_nonneg (α:=ℝ) H]
    have final:=peak_tradeoff a k d kp dp largeR (fun _=>abs_nonneg _) mass energy pairs upper
    dsimp only [k,d] at final
    change D.card≤10000*(H+6)^3
    exact_mod_cast final
  have d1:1≤H+6:=by omega
  have d3:H+6≤(H+6)^3:=by nlinarith only [Nat.mul_le_mul_left ((H+6)^2) d1,Nat.mul_le_mul_left (H+6) d1]
  change D.card≤10000*(H+6)^3
  omega

/-- For all sufficiently large cyclic two-bases with size one modulo three,
the positive part of the squared deficit is at least of order k^(1/3).
Every cyclic order and every ordinary full basis are allowed. -/
theorem ordinary_cubic_deficit :
    ∃ K:ℕ, ∀ (q:ℕ+) (D:Finset (ZMod q)), K≤D.card → D+D=univ → D.card%3=1 →
      D.card≤10000*(D.card^2-2*q.val+6)^3 := by
  obtain ⟨K,h⟩:=bounded_fiber_cubic_deficit
  refine ⟨K,?_⟩
  intro q D big full size
  simpa only [ZMod.card] using h _ (cyclic_fiber q) (triple_fiber q) D big full size

/-- In abelian groups of order coprime to six both torsion hypotheses
are automatic, irrespective of the number of generators. -/
theorem coprime_six_cubic_deficit :
    ∃ K:ℕ, ∀ (G:Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      (Nat.card G).Coprime 6 → ∀ D:Finset G, K≤D.card → D+D=univ → D.card%3=1 →
      D.card≤10000*(D.card^2-2*Fintype.card G+6)^3 := by
  obtain ⟨K,h⟩:=bounded_fiber_cubic_deficit
  refine ⟨K,?_⟩
  intro G _ _ _ cop
  have single (n:ℕ) (div:n∣6) (t:G):(univ.filter (fun y:G=>n • y=t)).card≤1:=by
    have inj: Function.Injective (fun y:G=>n • y) := (cop.of_dvd_right div).nsmul_right_bijective.injective
    apply card_le_one.mpr
    intro x hx y hy
    exact inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  apply h
  · intro t
    have eq (y:G):2 • y=y+y:=two_nsmul y
    have b:=single 2 (by decide) t
    simp only [eq] at b
    omega
  · intro t
    have eq (y:G):3 • y=y+y+y:=by rw [show 3=2+1 by decide,add_nsmul,two_nsmul,one_nsmul]
    have b:=single 3 (by decide) t
    simp only [eq] at b
    omega

#print axioms bounded_fiber_cubic_deficit
#print axioms ordinary_cubic_deficit
#print axioms coprime_six_cubic_deficit
end Green33DilatedProfile
