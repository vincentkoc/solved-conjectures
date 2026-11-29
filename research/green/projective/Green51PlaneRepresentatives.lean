import Green51TightPlaneProfiles

/-! # Certificates for the twenty representative plane profiles -/

namespace Green51AffineRows
open Finset
def profile (n:ℕ) (a:Axis) : Fin 3 := ⟨n/3^a.val%3, by omega⟩
def index (o:Profile) := ∑ a:Axis,(o a).val*3^a.val
def OnlyOne (o:Profile) := ∀ a b,live o a → live o b → a=b
def Regular (o:Profile) (w:Axis → ℕ) := OnlyOne o ∨
  ∃ z:Row,(∀ a,sees o z a) ∧ ∀ r,r≠z → Tight o w r
def Rigid (o:Profile) := ∀ w:Axis → ℕ,(∀ a,live o a → 0<w a) → Stable o w → Regular o w

theorem splittable_rigid {o:Profile} (a b:Axis) (ne:a≠b) (ha:live o a) (hb:live o b)
    (never:∀ r,least o r → ¬together o a b r) : Rigid o := by
  intro w pos stable
  obtain ⟨r,low,meet⟩ := stable a b ne ha hb
  exact False.elim (never r (tight_least pos low) meet)

theorem need_pair {o:Profile} (r:Row) (a b:Axis) (ne:a≠b) (ha:live o a) (hb:live o b)
    (only:∀ i,least o i → together o a b i → i=r) : forced o r := ⟨a,b,ne,ha,hb,only⟩

theorem dominated_rigid {o:Profile} {r s x y:Row} (a:Axis) (one:forced o r) (two:forced o s)
    (dom:∀ i,tally o x y i≤tally o r s i) (act:live o a)
    (lt:tally o x y a<tally o r s a) : Rigid o := by
  intro w pos stable
  exact (crossing_impossible pos stable one two dom ⟨_,act,lt⟩).elim

instance decTogether (o:Profile) (a b:Axis) (r:Row) : Decidable (together o a b r) := inferInstanceAs (Decidable (_ ∧ _))

theorem profile_0 : Rigid (profile 0) := by
  intro _ _ _
  left
  unfold OnlyOne
  decide +kernel

theorem profile_1 : Rigid (profile 1) := by
  intro _ _ _
  left
  unfold OnlyOne
  decide +kernel

theorem profile_4 : Rigid (profile 4) := by
  apply splittable_rigid 0 1 <;> decide +kernel

theorem profile_13 : Rigid (profile 13) := by
  apply splittable_rigid 0 1 <;> decide +kernel

theorem profile_14 : Rigid (profile 14) := by
  apply splittable_rigid 0 1 <;> decide +kernel

theorem profile_31 : Rigid (profile 31) := by
  apply splittable_rigid 0 1 <;> decide +kernel

theorem profile_40 : Rigid (profile 40) := by
  apply splittable_rigid 0 1 <;> decide +kernel

theorem profile_41 : Rigid (profile 41) := by
  apply splittable_rigid 0 1 <;> decide +kernel

theorem profile_120 : Rigid (profile 120) := by
  apply splittable_rigid 1 2 <;> decide +kernel

theorem profile_121 : Rigid (profile 121) := by
  apply splittable_rigid 0 1 <;> decide +kernel

theorem profile_122 : Rigid (profile 122) := by
  apply splittable_rigid 0 1 <;> decide +kernel

theorem profile_123 : Rigid (profile 123) := by
  apply splittable_rigid 1 2 <;> decide +kernel

theorem profile_124 : Rigid (profile 124) := by
  apply splittable_rigid 0 1 <;> decide +kernel

theorem profile_364 : Rigid (profile 364) := by
  apply splittable_rigid 0 1 <;> decide +kernel

theorem profile_365 : Rigid (profile 365) := by
  apply splittable_rigid 0 1 <;> decide +kernel

theorem profile_377 : Rigid (profile 377) := by
  apply dominated_rigid (r:=0) (s:=3) (x:=1) (y:=2) 2
  · apply need_pair _ 1 2 <;> decide +kernel
  · apply need_pair _ 4 5 <;> decide +kernel
  all_goals decide +kernel

theorem profile_1093 : Rigid (profile 1093) := by
  apply splittable_rigid 0 1 <;> decide +kernel

theorem profile_1094 : Rigid (profile 1094) := by
  apply splittable_rigid 0 1 <;> decide +kernel

theorem profile_1097 : Rigid (profile 1097) := by
  apply dominated_rigid (r:=1) (s:=2) (x:=0) (y:=3) 2
  · apply need_pair _ 4 6 <;> decide +kernel
  · apply need_pair _ 5 6 <;> decide +kernel
  all_goals decide +kernel

theorem profile_1106 : Rigid (profile 1106) := by
  intro w pos stable
  right
  refine ⟨4,by decide +kernel,fun r ne => tight_forced pos stable ?_⟩
  fin_cases r
  · apply need_pair _ 1 2 <;> decide +kernel
  · apply need_pair _ 4 6 <;> decide +kernel
  · apply need_pair _ 5 6 <;> decide +kernel
  · apply need_pair _ 4 5 <;> decide +kernel
  · exact (ne rfl).elim
  · apply need_pair _ 3 5 <;> decide +kernel
  · apply need_pair _ 3 4 <;> decide +kernel
  · apply need_pair _ 3 6 <;> decide +kernel
end Green51AffineRows

#print axioms Green51AffineRows.profile
#print axioms Green51AffineRows.index
#print axioms Green51AffineRows.OnlyOne
#print axioms Green51AffineRows.Regular
#print axioms Green51AffineRows.Rigid
#print axioms Green51AffineRows.splittable_rigid
#print axioms Green51AffineRows.need_pair
#print axioms Green51AffineRows.dominated_rigid
#print axioms Green51AffineRows.profile_0
#print axioms Green51AffineRows.profile_1
#print axioms Green51AffineRows.profile_4
#print axioms Green51AffineRows.profile_13
#print axioms Green51AffineRows.profile_14
#print axioms Green51AffineRows.profile_31
#print axioms Green51AffineRows.profile_40
#print axioms Green51AffineRows.profile_41
#print axioms Green51AffineRows.profile_120
#print axioms Green51AffineRows.profile_121
#print axioms Green51AffineRows.profile_122
#print axioms Green51AffineRows.profile_123
#print axioms Green51AffineRows.profile_124
#print axioms Green51AffineRows.profile_364
#print axioms Green51AffineRows.profile_365
#print axioms Green51AffineRows.profile_377
#print axioms Green51AffineRows.profile_1093
#print axioms Green51AffineRows.profile_1094
#print axioms Green51AffineRows.profile_1097
#print axioms Green51AffineRows.profile_1106
