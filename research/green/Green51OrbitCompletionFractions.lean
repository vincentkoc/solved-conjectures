import Green51OrbitPopulations

/-! # The fraction of each level that extends to eighteen points -/

open Finset Green50Downsets Green51SixteenSites Green51TenDimensions Green51CompletionNumbers
open Green51FifteenModels
open scoped Classical
namespace Green51OrbitPopulations
local notation "V" => Cube 11

noncomputable def extendible (n : ℕ) := (level n).filter (fun A => (completions A).Nonempty)

private theorem positive_fifteen {A : Finset V} (h : A∈level 15) :
    (completions A).Nonempty ↔ (extensions A).card≠72 := by
  obtain ⟨i,d,c,_⟩ := fifteen (in_level.mp h).1 (in_level.mp h).2
  rw [←card_pos,d,c];fin_cases i <;> decide

private theorem positive_sixteen {A : Finset V} (h : A∈level 16) :
    (completions A).Nonempty ↔ (extensions A).card≠0 := by
  rw [←card_pos,sixteen (in_level.mp h).1];omega

private theorem partition_card (n d : ℕ)
    (match_ : ∀A∈level n,(completions A).Nonempty ↔ (extensions A).card≠d) :
    (extendible n).card+(layer n d).card=(level n).card := by
  have eq : ((level n).filter fun A => ¬(completions A).Nonempty)=layer n d := by
    apply filter_congr;intro A h;simpa only [match_ A h,not_not]
  exact eq ▸ Finset.card_filter_add_card_filter_not (s:=level n) (fun A => (completions A).Nonempty)

theorem completion_fractions :
    164827*(extendible 15).card=43867*(level 15).card ∧
    541*(extendible 16).card=121*(level 16).card := by
  have q := partition_card 15 72 (fun _ h => positive_fifteen h)
  have p := partition_card 16 0 (fun _ h => positive_sixteen h)
  have c : (layer 16 0).card=2048281152315375121425684231723417600 := populations.1 2
  have d : (layer 15 72).card=341380192052562520237614038620569600 := populations.2 3
  obtain ⟨a,b⟩ := populations_total
  omega

end Green51OrbitPopulations
#print axioms Green51OrbitPopulations.completion_fractions
