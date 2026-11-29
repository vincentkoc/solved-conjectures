import Green51ColumnGroup

/-! # Certificates for point stabilizers of the six-dimensional column group -/

open Finset MulAction
namespace Green51ColumnGroup

def digit (w tape i : ℕ) := (tape >>> (w*i)) % 2^w
def color (tape : ℕ) (x : Word) := digit 7 tape x.val
def entry (tape : ℕ) (x : Word) : Word := ⟨digit 6 tape x.val,Nat.mod_lt _ (by decide)⟩

private theorem plus_assoc (a b c : Word) : plus (plus a b) c=plus a (plus b c) :=
  Fin.ext (Nat.xor_assoc ..)
private theorem plus_comm (a b : Word) : plus a b=plus b a := Fin.ext (Nat.xor_comm ..)
private theorem plus_self (x : Word) : plus x x=0 := Fin.ext (Nat.xor_self _)
private theorem plus_zero (x : Word) : plus x 0=x := Fin.ext (Nat.xor_zero _)
private theorem zero_plus (x : Word) : plus 0 x=x := (plus_comm ..).trans (plus_zero _)

def sums : List Word → List Word
  | [] => [0]
  | x::xs => let s := sums xs; s ++ s.map (plus x)

private theorem closed {P : Word → Prop} {s : List Word} (z : P 0)
    (add : ∀ a b,P a → P b → P (plus a b)) (base : ∀ x∈s,P x) :
    ∀ y∈sums s,P y := by
  induction s with
  | nil => simpa [sums]
  | cons x xs ih =>
    have sub := ih (fun a ha => base a (List.mem_cons_of_mem _ ha))
    intro y hy
    rcases List.mem_append.mp hy with h|h
    · exact sub y h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact add x a (base _ (List.mem_cons_self ..)) (sub _ ha)

private def axes : List Word := [1,2,4,8,16,32]
private theorem spans : ∀ x : Word,x∈sums axes := by decide +kernel

def WitnessOK (h : Word → ℕ) (t : ℕ) : Prop :=
  entry t 0=0 ∧ (∀ x,entry t x=0 → x=0) ∧ (∀ x,h (entry t x)=h x) ∧
  ∀ a∈axes,∀ x,entry t (plus x a)=plus (entry t x) (entry t a)
instance (h : Word → ℕ) (t : ℕ) : Decidable (WitnessOK h t) := by unfold WitnessOK;infer_instance

theorem realizes {h : Word → ℕ} {t : ℕ} (v : WitnessOK h t) :
    ∃ g : group h,∀ x,g.val x=entry t x := by
  let f := entry t
  obtain ⟨fz,ker,col,axis⟩ := v
  let P (y : Word) := ∀ x,f (plus x y)=plus (f x) (f y)
  have z : P 0 := fun x => by simp [f,plus_zero,fz]
  have add (a b : Word) (ha : P a) (hb : P b) : P (plus a b) := by
    intro x
    rw [←plus_assoc,hb,ha,plus_assoc,hb]
  have all (x y) : f (plus x y)=plus (f x) (f y) := closed z add axis y (spans y) x
  have inj : Function.Injective f := by
    intro x y same
    have eq : plus x y=0 := ker _ (by change f (plus x y)=0;rw [all,same,plus_self])
    have e := congrArg (plus x) eq
    simpa only [←plus_assoc,plus_self,zero_plus,plus_zero] using e.symm
  let p := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  exact ⟨⟨p,col,all⟩,fun _ => rfl⟩

def Stable (h : Word → ℕ) (s : List Word) (t : ℕ) : Prop :=
  ∀ g : group h,(∀ x∈s,g.val x=x) → ∀ x,color t (g.val x)=color t x

theorem initial {h : Word → ℕ} {s : List Word} {t : ℕ}
    (given : ∀ x,color t x=if x∈s then 64+x.val else h x) : Stable h s t := by
  intro g fixes x
  by_cases hx : x∈s
  · rw [fixes x hx]
  · have hn : g.val x∉s := fun hmem => hx (g.val.injective (fixes _ hmem) ▸ hmem)
    rw [given,given,if_neg hx,if_neg hn,g.property.1]

def weight (c : ℕ) (x : Word) : ℕ :=
  ∑ y : Word,2^(color c y)*3^(color c (plus x y))

theorem refine {h : Word → ℕ} {s : List Word} {c d : ℕ} (p : ℕ) (old : Stable h s c)
    (table : ∀ x,color d x=((1000000007*color c x+weight c x)%p)%127) : Stable h s d := by
  intro g fixes x
  have same := old g fixes
  have w : weight c (g.val x)=weight c x := by
    unfold weight
    rw [←Equiv.sum_comp g.val (fun y => 2^(color c y)*3^(color c (plus (g.val x) y)))]
    apply Finset.sum_congr rfl
    intro y _
    rw [←g.property.2,same,same]
  rw [table,table,same,w]

noncomputable def order (h : Word → ℕ) (s : List Word) :=
  Nat.card (fixingSubgroup (group h) (s.toFinset : Set Word))

theorem root (h : Word → ℕ) : order h []=Nat.card (group h) := by
  simp only [order,List.toFinset_nil,coe_empty,fixingSubgroup_empty]
  exact Nat.card_congr (Subgroup.topEquiv (G:=group h)).toEquiv

theorem finish (h : Word → ℕ) {s : List Word} (full : ∀ x : Word,x∈sums s) :
    order h s=1 := by
  refine Nat.card_eq_one_iff_exists.mpr ⟨1,?_⟩
  intro g
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have add := g.val.property.2
  have gz : g.val.val 0=0 := by simpa only [plus_self] using add 0 0
  have fixes := (mem_fixingSubgroup_iff (group h)).mp g.property
  exact closed (P:=fun y => g.val.val y=y) gz (fun a b ha hb => by rw [add,ha,hb])
    (fun a ha => fixes a (List.mem_toFinset.mpr ha)) x (full x)

theorem fixed {h : Word → ℕ} {s : List Word} {c : ℕ} (x : Word)
    (stable : Stable h s c) (only : ∀ y : Word,color c y=color c x → y=x) :
    order h s=order h (x::s) := by
  unfold order
  have same : fixingSubgroup (group h) (s.toFinset : Set Word)=
      fixingSubgroup (group h) ((x::s).toFinset : Set Word) := by
    ext g
    rw [mem_fixingSubgroup_iff,mem_fixingSubgroup_iff]
    constructor
    · intro hg y hy
      rcases List.mem_cons.mp (List.mem_toFinset.mp hy) with eq|hab
      · subst y
        exact only _ (stable g (fun a ha => hg a (List.mem_toFinset.mpr ha)) x)
      · exact hg y (List.mem_toFinset.mpr hab)
    · intro hg y hy
      exact hg y (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hy)))
  rw [same]

def targets (ws : List (Word × ℕ)) := (ws.map Prod.fst).toFinset

theorem step {h : Word → ℕ} {s : List Word} {c : ℕ} (x : Word)
    (ws : List (Word × ℕ)) (n : ℕ) (stable : Stable h s c)
    (upper : ∀ y : Word,color c y=color c x → y∈targets ws)
    (maps : ∀ w∈ws,WitnessOK h w.2 ∧ (∀ a∈s,entry w.2 a=a) ∧ entry w.2 x=w.1)
    (size : (targets ws).card=n) : order h s=n*order h (x::s) := by
  let H := fixingSubgroup (group h) (s.toFinset : Set Word)
  have eq : orbit H x=(targets ws : Set Word) := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact upper _ (stable g.val (fun a ha => (mem_fixingSubgroup_iff (group h)).mp g.property a
        (List.mem_toFinset.mpr ha)) x)
    · intro hy
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
      obtain ⟨valid,fixes,moves⟩ := maps w hw
      obtain ⟨g,hg⟩ := realizes valid
      have mem : g∈H := (mem_fixingSubgroup_iff (group h)).mpr
        (fun a ha => (hg a).trans (fixes a (List.mem_toFinset.mp ha)))
      exact ⟨⟨g,mem⟩,(hg x).trans moves⟩
  have card : Nat.card (orbit H x)=n := by
    rw [eq]
    exact Nat.card_eq_fintype_card.trans ((Fintype.card_coe _).trans size)
  have result := Green51StabilizerChain.step (group h) (s.toFinset : Set Word) x
  rw [card] at result
  simpa only [order,List.toFinset_cons,Finset.coe_insert] using result

end Green51ColumnGroup
#print axioms Green51ColumnGroup.realizes
#print axioms Green51ColumnGroup.refine
#print axioms Green51ColumnGroup.step
#print axioms Green51ColumnGroup.finish
