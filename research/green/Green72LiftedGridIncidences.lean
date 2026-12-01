import Green72ThreeCornerLift

/-! A line containing two retained lifts of a modular class cannot meet another class. -/
namespace Green72LiftedGridIncidences
open Green72CentralWindow Green72ThreeCornerLift Green72DiagonalFibres Green72HyperbolaSecants

variable {p : ℕ} [Fact p.Prime]

theorem duplicate_class {h : ℤ} (hp : (p:ℤ)=2*h+1) {a b u v c : ZMod p} (hc : c≠0)
    (hab : a*b=c) (huv : u*v=c) {i j : Fin 3} (ij : i≠j) (k : Fin 3)
    (line : aligned (point h a b i) (point h a b j) (point h u v k)) : u=a ∧ v=b := by
  have pos : 0<(p:ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have an : a≠0 := fun z => hc (by simpa [z] using hab.symm)
  have bn : b≠0 := fun z => hc (by simpa [z] using hab.symm)
  have ab : point h a b i ≠ point h a b j := fun z => ij (eq_components z).2.2
  obtain ⟨ax,by'⟩ := residue h a b i
  obtain ⟨ux,vy⟩ := residue h u v k
  have dirs := axis_or_diagonal (p:= (p:ℤ)) (h:=h) (a:= (a.val:ℤ)) (b:=(b.val:ℤ)) i j
  change (point h a b i).1=(point h a b j).1 ∨ (point h a b i).2=(point h a b j).2 ∨
    rising (point h a b i)=rising (point h a b j) ∨ falling (point h a b i)=falling (point h a b j) at dirs
  rcases dirs with vert | horiz | rise | fall
  · have X : (point h a b i).1=(point h u v k).1 := by
      simpa using propagate ab line 1 0 (by simpa using vert)
    have U := congrArg (fun x : ℤ => (x:ZMod p)) X
    change ((point h a b i).1:ZMod p)=((point h u v k).1:ZMod p) at U
    rw [ax,ux] at U
    subst u
    exact ⟨rfl,mul_left_cancel₀ an (huv.trans hab.symm)⟩
  · have Y : (point h a b i).2=(point h u v k).2 := by
      simpa using propagate ab line 0 1 (by simpa using horiz)
    have V := congrArg (fun x : ℤ => (x:ZMod p)) Y
    change ((point h a b i).2:ZMod p)=((point h u v k).2:ZMod p) at V
    rw [by',vy] at V
    subst v
    exact ⟨mul_right_cancel₀ bn (huv.trans hab.symm),rfl⟩
  · have E : rising (point h a b i)=rising (point h u v k) := by
      simpa [rising,sub_eq_add_neg,add_comm] using
        propagate ab line (-1) 1 (by simpa [rising,sub_eq_add_neg,add_comm] using rise)
    have M := congrArg (fun x : ℤ => (x:ZMod p)) E.symm
    change (((point h u v k).2-(point h u v k).1:ℤ):ZMod p)=
      (((point h a b i).2-(point h a b i).1:ℤ):ZMod p) at M
    push_cast at M
    rw [ax,by',ux,vy] at M
    rcases rising_partner (huv.trans hab.symm) M with good | ⟨rfl,rfl⟩
    · exact good
    · exact False.elim ((rising_separate hp pos ij rise k) (by simpa [point,neg_coord an,neg_coord bn] using E))
  · have E : falling (point h a b i)=falling (point h u v k) := by
      simpa [falling,add_comm] using
        propagate ab line 1 1 (by simpa [falling,add_comm] using fall)
    have M := congrArg (fun x : ℤ => (x:ZMod p)) E.symm
    change (((point h u v k).2+(point h u v k).1:ℤ):ZMod p)=
      (((point h a b i).2+(point h a b i).1:ℤ):ZMod p) at M
    push_cast at M
    rw [ax,by',ux,vy] at M
    rcases falling_partner (huv.trans hab.symm) M with good | ⟨rfl,rfl⟩
    · exact good
    · exact False.elim ((falling_separate pos ij fall k) E)


theorem two_lifts {h : ℤ} (hp : (p:ℤ)=2*h+1) {a b u v c : ZMod p} (hc : c≠0)
    (hab : a*b=c) (huv : u*v=c) (i j k : Fin 3)
    (line : aligned (point h a b i) (point h a b j) (point h u v k)) :
    point h a b i=point h a b j ∨ point h a b i=point h u v k ∨ point h a b j=point h u v k := by
  by_cases ij : i=j
  · exact Or.inl (congrArg (point h a b) ij)
  obtain ⟨ua,vb⟩ := duplicate_class hp hc hab huv ij k line
  subst u
  subst v
  by_cases ik : i=k
  · exact Or.inr (Or.inl (congrArg (point h a b) ik))
  by_cases jk : j=k
  · exact Or.inr (Or.inr (congrArg (point h a b) jk))
  exact False.elim (three_corners (by exact_mod_cast (Fact.out : p.Prime).pos) ij ik jk line)

theorem no_triple {h : ℤ} (hp : (p:ℤ)=2*h+1) {a b u v x y c : ZMod p} (hc : c≠0)
    (hab : a*b=c) (huv : u*v=c) (hxy : x*y=c) (i j k : Fin 3)
    (line : aligned (point h a b i) (point h u v j) (point h x y k)) :
    point h a b i=point h u v j ∨ point h a b i=point h x y k ∨ point h u v j=point h x y k := by
  have L := congrArg (fun z : ℤ => (z:ZMod p)) line
  change ((((point h u v j).1-(point h a b i).1)*((point h x y k).2-(point h a b i).2):ℤ):ZMod p)=
    ((((point h u v j).2-(point h a b i).2)*((point h x y k).1-(point h a b i).1):ℤ):ZMod p) at L
  push_cast at L
  obtain ⟨A,B⟩ := residue h a b i
  obtain ⟨U,V⟩ := residue h u v j
  obtain ⟨X,Y⟩ := residue h x y k
  rw [A,B,U,V,X,Y] at L
  rcases repeated_pair hc hab huv hxy L with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact two_lifts hp hc hab hxy i j k line
  · have swap : aligned (point h a b i) (point h a b k) (point h u v j) := by
      unfold aligned at line ⊢
      linear_combination -line
    rcases two_lifts hp hc hab huv i k j swap with e | e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    · exact Or.inr (Or.inr e.symm)
  · have rot : aligned (point h u v j) (point h u v k) (point h a b i) := by
      unfold aligned at line ⊢
      linear_combination line
    rcases two_lifts hp hc huv hab j k i rot with e | e | e
    · exact Or.inr (Or.inr e)
    · exact Or.inl e.symm
    · exact Or.inr (Or.inl e.symm)

#print axioms Green72LiftedGridIncidences.duplicate_class
#print axioms Green72LiftedGridIncidences.two_lifts
#print axioms Green72LiftedGridIncidences.no_triple
end Green72LiftedGridIncidences
