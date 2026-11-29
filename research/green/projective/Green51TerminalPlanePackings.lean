import Green51StablePlaneOrbits
import Green51BalancedPlaneStar
import Green51MinimumPlaneRows
import Green51ParityPackingExtension

/-! # Packing every terminal system of affine columns -/

namespace Green51AffineRows
open Finset

theorem active_weight {w:Cell} (stop:stuck w) (a:Axis) : w (activeCol w a)=weight w a := by
  rcases pair_exclusive stop a with z|z <;>
    by_cases f:0<w (axisCol a false) <;> by_cases s:0<w (axisCol a true) <;>
    simp_all [activeCol,orientation,weight,Nat.not_lt]

theorem star_sub {w:Cell} (stop:stuck w) {z:Row} {t:ℕ}
    (throughAll:∀ a,sees (orientation w) z a) (same:∀ a,weight w a=t) :
    (w 1) • atom 1+t • star z≤w := by
  intro c
  by_cases non:2≤c.val
  · have ne : c≠1 := by rintro rfl;change 2≤1 at non;omega
    have zero : atom 1 c=0 := by simp [atom,Pi.single_apply,ne]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero,mul_zero,zero_add]
    by_cases pos:hit c z=true
    · obtain h|h|⟨a,b,e⟩ := unique_axis c
      · subst c;change 2≤0 at non;omega
      · exact (ne h).elim
      · have orient : ∀ a b d z,hit (axisCol a b) z=true → hit (axisCol a d) z=true → b=d :=
          by decide +kernel
        have chosen := orient a b (decide (orientation w a=2)) z (e.symm ▸ pos) (throughAll a).2
        have wEq : w c=t := by rw [←e,chosen];exact (active_weight stop a).trans (same a)
        simp [star,non,pos,wEq]
    · simp [star,pos]
  · have zero : star z c=0 := by simp [star,non]
    simpa [Pi.add_apply,Pi.smul_apply,zero] using (full_cell w c)

theorem one_empty {o:Profile} (one:OnlyOne o) : ∃ r,∀ a,¬sees o r a := by
  by_cases ex:∃ a,live o a
  · obtain ⟨a,ha⟩ := ex
    have miss : ∀ a b,∃ r,hit (axisCol a b) r=false := by decide +kernel
    obtain ⟨r,hr⟩ := miss a (decide (o a=2))
    refine ⟨r,fun b hb => ?_⟩
    obtain rfl := one a b ha hb.1
    exact Bool.noConfusion (hr.symm.trans hb.2)
  · exact ⟨0,fun a h => ex ⟨a,h.1⟩⟩

def Normal (w:Cell) := ∃ a t:ℕ,floorMass w=a+3*t ∧ Packed w (a+tiles t)

theorem terminal {w:Cell} (stop:stuck w) (odd:∀ r,mass w r%2=1) : Normal w := by
  have basic : Packed ((w 1) • atom 1) (w 1) := by
    simpa using packed_scale (packed_one one_cover) (w 1)
  obtain single|⟨z,allRows,tight⟩ := rigidity (orientation w) (weight w)
    (fun a h => (live_weight w h).1) (stable_profile stop)
  · obtain ⟨r,missing⟩ := one_empty single
    have eq : mass w r=w 1 := by simp [row_decompose stop,rowMass,missing]
    have low : floorMass w=w 1 := le_antisymm ((inf'_le (mass w) (mem_univ r)).trans_eq eq)
      (le_inf' _ _ (fun s _ => by rw [row_decompose stop];omega))
    have parity : w 1%2=1 := eq ▸ odd r
    exact ⟨w 1,0,by simpa using low,by simpa [tiles] using extend_packing (full_cell w) odd basic parity⟩
  · obtain ⟨t,same,rows⟩ := star_balance allRows tight
    have other : ∀ z:Row,∃ r:Row,r≠z := by decide +kernel
    obtain ⟨r,ne⟩ := other z
    have eq : mass w r=w 1+3*t := by rw [row_decompose stop,rows r ne]
    have eqMin : floorMass w=mass w r := le_antisymm (inf'_le _ (mem_univ r))
      (le_inf' _ _ (fun s _ => by rw [row_decompose stop r,row_decompose stop s];exact Nat.add_le_add_left (tight r ne s) _))
    have parity := odd r
    rw [eq] at parity
    have spec := tiles_spec t
    exact ⟨w 1,t,eqMin.trans eq,extend_packing (star_sub stop allRows same) odd
      (packed_add basic (star_pack z t)) (by omega)⟩
end Green51AffineRows

#print axioms Green51AffineRows.active_weight
#print axioms Green51AffineRows.star_sub
#print axioms Green51AffineRows.one_empty
#print axioms Green51AffineRows.Normal
#print axioms Green51AffineRows.terminal
