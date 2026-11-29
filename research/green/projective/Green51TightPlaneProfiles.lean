import Green51AffinePlanes

/-! # Minimum rows and forced intersections of plane pairs -/

namespace Green51AffineRows
open Finset

/-- A profile chooses one of the two parallel affine planes on each active axis. -/
abbrev Profile := Axis → Fin 3
def live (o:Profile) (a:Axis) := o a ≠ 0
instance decLive (o:Profile) (a:Axis) : Decidable (live o a) := inferInstanceAs (Decidable (o a ≠ 0))
def sees (o:Profile) (r:Row) (a:Axis) : Prop :=
  live o a ∧ hit (axisCol a (decide (o a=2))) r = true
instance decSees (o:Profile) (r:Row) (a:Axis) : Decidable (sees o r a) := inferInstanceAs (Decidable (_ ∧ _))
def below (o:Profile) (r s:Row) := ∀ a, sees o r a → sees o s a
instance decBelow (o:Profile) (r s:Row) : Decidable (below o r s) := Fintype.decidableForallFintype
def least (o:Profile) (r:Row) := ∀ s,below o s r → below o r s
instance decLeast (o:Profile) (r:Row) : Decidable (least o r) := Fintype.decidableForallFintype
def together (o:Profile) (a b:Axis) (r:Row) := sees o r a ∧ sees o r b
def forced (o:Profile) (r:Row) :=
  ∃ a b:Axis,a≠b ∧ live o a ∧ live o b ∧ ∀ s,least o s → together o a b s → s=r
def rowMass (o:Profile) (w:Axis → ℕ) (r:Row) := ∑ a,if sees o r a then w a else 0
def Tight (o:Profile) (w:Axis → ℕ) (r:Row) := ∀ s,rowMass o w r ≤ rowMass o w s
def Stable (o:Profile) (w:Axis → ℕ) := ∀ a b:Axis,a≠b → live o a → live o b →
  ∃ r,Tight o w r ∧ together o a b r

theorem tight_least {o:Profile} {w:Axis → ℕ} (pos:∀ a,live o a → 0<w a) {r:Row}
    (tight:Tight o w r) : least o r := by
  intro s sub a ha
  by_contra missing
  have strict : rowMass o w s<rowMass o w r := by
    apply sum_lt_sum
    · intro j _
      by_cases yes:sees o s j
      · rw [if_pos yes,if_pos (sub _ yes)]
      · simp [yes]
    · refine ⟨a,mem_univ _,?_⟩
      simpa [ha,missing] using pos a ha.1
  exact (tight s).not_gt strict

theorem tight_forced {o:Profile} {w:Axis → ℕ} (pos:∀ a,live o a → 0<w a)
    (stable:Stable o w) {r:Row} (need:forced o r) : Tight o w r := by
  obtain ⟨a,b,ne,ha,hb,only⟩ := need
  obtain ⟨s,low,pair⟩ := stable a b ne ha hb
  exact only _ (tight_least pos low) pair ▸ low

def tally (o:Profile) (r s:Row) (a:Axis) :=
  (if sees o r a then 1 else 0)+(if sees o s a then 1 else 0:ℕ)

theorem crossing_impossible {o:Profile} {w:Axis → ℕ} (pos:∀ a,live o a → 0<w a)
    (stable:Stable o w) {r s x y:Row} (one:forced o r) (two:forced o s)
    (dom:∀ a,tally o x y a ≤ tally o r s a)
    (strict:∃ a,live o a ∧ tally o x y a<tally o r s a) : False := by
  have count (i j:Row) : rowMass o w i+rowMass o w j=∑ a,tally o i j a*w a := by
    unfold rowMass
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro a _
    by_cases first:sees o i a <;> by_cases second:sees o j a <;> simp [tally,first,second,two_mul]
  have lt : rowMass o w x+rowMass o w y<rowMass o w r+rowMass o w s := by
    rw [count,count]
    apply sum_lt_sum (fun a _ => Nat.mul_le_mul_right _ (dom a))
    obtain ⟨a,ha,yes⟩ := strict
    exact ⟨a,mem_univ _,Nat.mul_lt_mul_of_pos_right yes (pos _ ha)⟩
  have h := Nat.add_le_add (tight_forced pos stable one x) (tight_forced pos stable two y)
  omega
end Green51AffineRows

#print axioms Green51AffineRows.Profile
#print axioms Green51AffineRows.live
#print axioms Green51AffineRows.sees
#print axioms Green51AffineRows.below
#print axioms Green51AffineRows.least
#print axioms Green51AffineRows.together
#print axioms Green51AffineRows.forced
#print axioms Green51AffineRows.rowMass
#print axioms Green51AffineRows.Tight
#print axioms Green51AffineRows.Stable
#print axioms Green51AffineRows.tight_least
#print axioms Green51AffineRows.tight_forced
#print axioms Green51AffineRows.tally
#print axioms Green51AffineRows.crossing_impossible
