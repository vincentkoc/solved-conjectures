import Green33TilingFiberCensus
import Green33TilingDivisorExclusion

/-! If a self-sum must cover a whole quotient fibre at equality, every
ordered pair there is diagonal. This forces a binary quotient and makes
the projecting tile a transversal. -/
namespace Green33TilingObstruction
open Finset
open scoped Classical Pointwise
variable {G K:Type*} [AddCommGroup G] [Fintype G] [AddCommGroup K]

theorem missing_fiber (π:G→+K) (onto:Function.Surjective π) (A B:Finset G)
    (tile:direct A B) (a₀:K) (one:∀ a∈A,π a=a₀) (size:A.card=B.card)
    (z:K) (cover:∀ g:G,π g=z → g∈B+B) :
    Function.Bijective (fun b:B=>π b) ∧ ∀ r:K,r+r=0 := by
  let X:={v:B×B // π ((v.1:G)+(v.2:G))=z}
  let Y:={g:G // π g=z}
  let f (v:X):Y:=⟨(v.val.1:G)+(v.val.2:G),v.property⟩
  have ontoF:Function.Surjective f:=by
    intro g
    obtain ⟨b,hb,c,hc,eq⟩:=mem_add.mp (cover g g.property)
    exact ⟨⟨(⟨b,hb⟩,⟨c,hc⟩),eq ▸ g.property⟩,Subtype.ext eq⟩
  have card:Fintype.card X=Fintype.card Y:=
    (card_fiberMass (fun v:B×B=>π ((v.1:G)+(v.2:G))) z).trans
      ((square_fiber π onto A B tile a₀ one size z).trans (card_fiberMass π z).symm)
  have inj:=((Fintype.bijective_iff_surjective_and_card f).mpr ⟨ontoF,card⟩).1
  have diagonal (b c:B) (h:π (b:G)+π (c:G)=z) : b=c:=by
    let v:X:=⟨(b,c),by simpa using h⟩
    let w:X:=⟨(c,b),by simpa [add_comm] using h⟩
    have equal:f v=f w:=Subtype.ext (add_comm _ _)
    exact congrArg (fun t:X=>t.val.1) (inj equal)
  have project:Function.Surjective (fun b:B=>π b):=by
    intro r
    obtain ⟨g,hg⟩:=onto (a₀+r)
    obtain ⟨⟨a,b⟩,til⟩:=tile.surjective g
    have eq:=congrArg π til
    change π ((a:G)+(b:G))=π g at eq
    rw [map_add,one a a.property,hg] at eq
    exact ⟨b,add_left_cancel eq⟩
  have comp (r:K):r=z-r:=by
    obtain ⟨b,hb⟩:=project r
    obtain ⟨c,hc⟩:=project (z-r)
    dsimp only at hb hc
    have eq:=diagonal b c (by rw [hb,hc];abel)
    exact hb.symm.trans ((congrArg (fun t:B=>π t) eq).trans hc)
  refine ⟨⟨?_,project⟩,?_⟩
  · intro b c e
    obtain ⟨d,hd⟩:=project (z-π (b:G))
    dsimp only at hd e
    have h:π (b:G)+π (d:G)=z:=by rw [hd];abel
    exact (diagonal b d h).trans ((diagonal c d (e ▸ h)).symm)
  · have zero:z=0:=by simpa using (comp 0).symm
    intro r
    have h:=comp r
    rwa [zero,zero_sub,←add_eq_zero_iff_eq_neg] at h

def layerCover {G:Type*} [AddCommGroup G] (A B:Finset G) (s t:G):Prop:=
  ∀ g:G, (∃ a∈A,∃ b∈A,s+(a+b)=g) ∨ (∃ a∈B,∃ b∈B,t+(a+b)=g)

theorem concentrated_cyclic {p:ℕ} [NeZero p] (large:1<p) (π:G→+ZMod p) (onto:Function.Surjective π)
    (A B:Finset G) (tile:direct A B) (size:A.card=B.card) (s t:G) (cover:layerCover A B s t)
    (single:constantOn A π) : B.card≤2 := by
  let _ : Fact (1<p):=⟨large⟩
  obtain ⟨a₀,one⟩:=single
  obtain ⟨z,ne⟩:=exists_ne (π s+(a₀+a₀)-π t)
  have target (g:G) (hz:π g=z):g∈B+B:=by
    rcases cover (t+g) with ⟨a,ha,b,hb,eq⟩|⟨a,ha,b,hb,eq⟩
    · have im:=congrArg π eq
      rw [map_add,map_add,map_add,one a ha,one b hb,hz] at im
      exact (ne (eq_sub_iff_add_eq.mpr ((add_comm z (π t)).trans im.symm))).elim
    exact mem_add.mpr ⟨a,ha,b,hb,add_left_cancel eq⟩
  obtain ⟨bij,binary⟩:=missing_fiber π onto A B tile a₀ one size z target
  have eq:(2:ZMod p)=0:=by simpa only [one_add_one_eq_two] using binary 1
  have div:p∣2:=(ZMod.natCast_eq_zero_iff ..).mp eq
  have order:=Fintype.card_congr (Equiv.ofBijective _ bij)
  rw [Fintype.card_coe,ZMod.card] at order
  exact order.le.trans (Nat.le_of_dvd (by decide) div)

#print axioms missing_fiber
#print axioms concentrated_cyclic
end Green33TilingObstruction
