import Green33CoreSignedError

/-! A representation over a self-reflecting noncentral sum has an orbit
under pair interchange and simultaneous reflection. -/
namespace Green33TorsionDeficit
open Finset Green33ReflectionRigidity Green33OddResidual Green33Multiplicity
open scoped Pointwise Classical
variable {G:Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def fixed (A:Finset G) (c:G):Finset G:=A.filter (fun a=>a+a=c)

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
private theorem two_mem {a b:G} {S:Finset G} (ha:a∈S) (hb:b∈S) (ne:a≠b) : 2≤S.card :=
  one_lt_card.mpr ⟨a,ha,b,hb,ne⟩

omit [Fintype G] in
private theorem partner {A:Finset G} {s a b:G} (ha:a∈A) (hb:b∈A) (eq:a+b=s) : a∈reflectedPart A s := by
  apply mem_filter.mpr;exact ⟨ha,by rwa [←eq,add_sub_cancel_left]⟩

omit [Fintype G] in
theorem ordinary_covered (A:Finset G) {s:G} (cover:s∈A+A) : 2≤reps A s+diagonalReps A s := by
  obtain ⟨a,ha,b,hb,eq⟩:=mem_add.mp cover
  by_cases same:a=b
  · subst b
    have rep:0<(reflectedPart A s).card:=card_pos.mpr ⟨a,partner ha ha eq⟩
    have diag:0<diagonalReps A s:=card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,eq⟩⟩
    rw [←card_reflectedPart];omega
  have rep:=two_mem (partner ha hb eq) (partner hb ha ((add_comm b a).trans eq)) same
  rw [←card_reflectedPart];omega

omit [Fintype G] in
theorem self_reflecting_fiber (A:Finset G) (c s:G) (stable:reflectedPart A c=A)
    (square:s+s=c+c) (non:s≠c) (cover:s∈A+A) :
    4≤reps A s+diagonalReps A s+reps (fixed A c) s := by
  obtain ⟨a,ha,b,hb,eq⟩:=mem_add.mp cover
  have mirror (x:G) (hx:x∈A):c-x∈A:=by
    have m:x∈reflectedPart A c:=by rwa [stable]
    exact (mem_filter.mp m).2
  have pair:(c-a)+(c-b)=s:=calc
    _ = (c+c)-(a+b) := by abel
    _ = s := by rw [eq,←square];abel
  have rev:b+a=s:=(add_comm ..).trans eq
  have rev':(c-b)+(c-a)=s:=(add_comm ..).trans pair
  have aa:=partner ha hb eq;have bb:=partner hb ha rev
  have ca:=partner (mirror a ha) (mirror b hb) pair
  have cb:=partner (mirror b hb) (mirror a ha) rev'
  rw [←card_reflectedPart,←card_reflectedPart]
  by_cases af:a+a=c
  · have bf:b+b=c:=calc
        _ = (s+s)-(a+a) := by rw [←eq];abel
        _ = c := by rw [square,af];abel
    have dist:a≠b:=by intro e;apply non;rw [←eq,←e,af]
    have fa:a∈fixed A c:=mem_filter.mpr ⟨ha,af⟩
    have fb:b∈fixed A c:=mem_filter.mpr ⟨hb,bf⟩
    have first:=two_mem aa bb dist
    have second:=two_mem (partner fa fb eq) (partner fb fa rev) dist
    omega
  have ac:a≠c-a:=by
    intro h;apply af
    calc
      a+a = (c-a)+a := congrArg (·+a) h
      _ = c := by abel
  by_cases same:a=b
  · subst b
    have first:=two_mem aa ca ac
    have second:=two_mem (S:=A.filter (fun x=>x+x=s)) (mem_filter.mpr ⟨ha,eq⟩)
      (mem_filter.mpr ⟨mirror a ha,pair⟩) ac
    change 4≤_+(A.filter (fun x=>x+x=s)).card+_
    omega
  have bc:b≠c-b:=by
    intro h;apply af
    have fix:b+b=c:=calc
      b+b = (c-b)+b := congrArg (·+b) h
      _ = c := by abel
    calc
      a+a = (s+s)-(b+b) := by rw [←eq];abel
      _ = c := by rw [square,fix];abel
  have cross:a≠c-b:=by intro e;apply non;rw [←eq,e];abel
  have cross':b≠c-a:=by intro e;apply non;rw [←eq,e];abel
  have ab':c-a≠c-b:=by intro e;apply same;exact sub_right_inj.mp e
  have sub:({a,b,c-a,c-b}:Finset G)⊆reflectedPart A s:=by
    intro x hx;simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have four:({a,b,c-a,c-b}:Finset G).card=4:=by
    simp [same,ac,bc,cross,cross',ab']
  have bound:=card_le_card sub;omega

#print axioms self_reflecting_fiber
end Green33TorsionDeficit
