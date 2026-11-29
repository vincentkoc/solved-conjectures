import Green51LabelledOrbitRelations

/-! # Exact labelled populations of fifteen- and sixteen-point avoiders -/

open Finset Green50Downsets Green51SixteenSites Green51TenDimensions Green51CompletionNumbers
open Green51FifteenModels
open scoped Classical
namespace Green51OrbitPopulations
local notation "V" => Cube 11

def totals16 : Fin 3 → ℕ := ![78029758183442861768597494541844480,512070288078843780356421057930854400,2048281152315375121425684231723417600]
def totals15 : Fin 4 → ℕ := ![76200935726018419695895990763520,73152898296977682908060151132979200,50574843267046299294461339054899200,341380192052562520237614038620569600]

private theorem recover (m r : ℕ → ℕ)
    (u : ∀j : Fin 3,m (midDegree j)*midDegree j=
      1092416614568200064760364923585822720*((deletionDegrees 3).count (midDegree j)))
    (v : ∀i : Fin 4,∀j : Fin 3,r (degree i)*childTable i j=
      m (midDegree j)*((deletionDegrees (parentIndex j)).count (degree i))) :
    (∀i : Fin 3,m (midDegree i)=totals16 i) ∧
    (∀i : Fin 4,r (degree i)=totals15 i) := by
  have a := u 0
  have b := u 1
  change m 28*28=1092416614568200064760364923585822720*2 at a
  change m 32*32=1092416614568200064760364923585822720*15 at b
  have r0 := v 0 0
  have r1 := v 1 0
  have r2 := v 2 1
  have r3 := v 3 2
  have c := v 1 2
  change r 1024*1024=m 28*1 at r0
  change r 184*16=m 28*15 at r1
  change r 81*81=m 32*8 at r2
  change r 72*72=m 0*12 at r3
  change r 184*112=m 0*4 at c
  constructor
  · intro i;fin_cases i
    · change m 28=78029758183442861768597494541844480;omega
    · change m 32=512070288078843780356421057930854400;omega
    · change m 0=2048281152315375121425684231723417600;omega
  · intro i;fin_cases i
    · change r 1024=76200935726018419695895990763520;omega
    · change r 184=73152898296977682908060151132979200;omega
    · change r 81=50574843267046299294461339054899200;omega
    · change r 72=341380192052562520237614038620569600;omega

theorem populations :
    (∀i : Fin 3,(layer 16 (midDegree i)).card=totals16 i) ∧
    (∀i : Fin 4,(layer 15 (degree i)).card=totals15 i) := by
  apply recover (fun d => (layer 16 d).card) (fun d => (layer 15 d).card)
  · intro j;exact mass_seventeen ▸ incidence_sixteen j
  · exact incidence_fifteen

theorem total_by_degree (n : ℕ) (D : Finset ℕ)
    (all : ∀A∈level n,(extensions A).card∈D) : (level n).card=∑d∈D,(layer n d).card :=
  Finset.card_eq_sum_card_fiberwise (f:=fun A => (extensions A).card) (s:=level n) (t:=D) all

private theorem sum15 (vcount : ℕ → ℕ) (v : ∀i : Fin 4,vcount (degree i)=totals15 i) :
    (∑ d∈({1024,184,81,72}:Finset ℕ),vcount d)=465184134552312520859831424799211520 := by
  have d := v 0
  have e := v 1
  have f := v 2
  have g := v 3
  change vcount 1024=76200935726018419695895990763520 at d
  change vcount 184=73152898296977682908060151132979200 at e
  change vcount 81=50574843267046299294461339054899200 at f
  change vcount 72=341380192052562520237614038620569600 at g
  norm_num [d,e,f,g]

private theorem sum16 (f : ℕ → ℕ) (u : ∀i : Fin 3,f (midDegree i)=totals16 i) :
    (∑ d∈({28,32,0}:Finset ℕ),f d)=2638381198577661763550702784196116480 := by
  have a := u 0
  have b := u 1
  have c := u 2
  change f 28=78029758183442861768597494541844480 at a
  change f 32=512070288078843780356421057930854400 at b
  change f 0=2048281152315375121425684231723417600 at c
  norm_num [a,b,c]

theorem populations_total :
    (level 15).card=465184134552312520859831424799211520 ∧
    (level 16).card=2638381198577661763550702784196116480 := by
  obtain ⟨u,v⟩ := populations
  have p15 := total_by_degree 15 {1024,184,81,72} (by
    intro A ha
    obtain ⟨n,s⟩ := in_level.mp ha
    obtain ⟨i,_,deg⟩ := Green51FifteenOrbits.classification n s
    rw [deg];fin_cases i <;> decide)
  have p16 := total_by_degree 16 {28,32,0} (by
    intro A ha
    obtain ⟨n,s⟩ := in_level.mp ha
    rcases Green51SixteenOrbits.classification n s with ⟨_,eq⟩|⟨_,eq⟩|⟨_,eq⟩ <;> rw [eq] <;> decide)
  exact ⟨p15.trans (sum15 _ v),p16.trans (sum16 _ u)⟩

end Green51OrbitPopulations
#print axioms Green51OrbitPopulations.populations
#print axioms Green51OrbitPopulations.populations_total
