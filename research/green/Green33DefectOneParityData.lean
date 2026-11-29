import Green33DefectOneHallMarginals
import Green33DefectOneCharacterObstructions

/-! Orient the parity tiles by their sizes and project the actual
centered label mask to an arbitrary odd quotient. -/
namespace Green33FiniteDefectOne
noncomputable section
open Finset Green33SquareOrder Green33EvenOrderDefect Green33ReflectionRigidity Green33TorsionDeficit
open scoped Classical Pointwise
variable {G K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup K] [Fintype K] [DecidableEq K]

structure LayerData (D:Finset G) (π:G→+ZMod 2) (m:ℕ) where
  X:Mask G
  Y:Mask G
  massX:total X=m
  massY:total Y=(m+1:ℕ)
  posX:∀ z,0≤X.coeff z
  posY:∀ z,0≤Y.coeff z
  symY:∀ z,Y.coeff (-z)=Y.coeff z
  tile:X*Y=labels (groupFiber π 1)
  sum:X+Y=labels D

theorem parity_data (D:Finset G) (m:ℕ) (k:D.card=2*m+1) (ord:Fintype.card G=2*(m*(m+1)))
    (stable:reflectedPart D 0=D) (full:D+D=univ) (π:G→+ZMod 2) (onto:Function.Surjective π):
    Nonempty (LayerData D π m):=by
  let A:=D.filter (fun z=>π z=0)
  let B:=D.filter (fun z=>π z≠0)
  obtain ⟨sizes,tile,sum⟩:=parity_layers D m k ord full π onto
  have neg (x:G):-x∈D ↔ x∈D:=by simpa only [stable,zero_sub] using reflect_mem_iff D 0 x
  have sa (x:G):(labels A).coeff (-x)=(labels A).coeff x:=by simp only [A,labels_coeff,mem_filter,neg,map_neg,neg_eq_zero]
  have sb (x:G):(labels B).coeff (-x)=(labels B).coeff x:=by simp only [B,labels_coeff,mem_filter,neg,map_neg,ne_eq,neg_eq_zero]
  rcases sizes with ⟨aa,bb⟩|⟨bb,aa⟩
  · exact ⟨⟨labels A,labels B,(label_total A).trans (congrArg Nat.cast aa),(label_total B).trans (congrArg Nat.cast bb),
      labels_pos A,labels_pos B,sb,tile,sum⟩⟩
  exact ⟨⟨labels B,labels A,(label_total B).trans (congrArg Nat.cast bb),(label_total A).trans (congrArg Nat.cast aa),
    labels_pos B,labels_pos A,sa,(mul_comm ..).trans tile,(add_comm ..).trans sum⟩⟩

theorem odd_kills_binary (φ:G→+K) (odd:Odd (Fintype.card K)) (x:G) (h:x+x=0):φ x=0:=by
  apply (double_bijective odd).injective
  change φ x+φ x=0+0
  rw [←map_add,h,map_zero,zero_add]

theorem LayerData.project {D:Finset G} {π:G→+ZMod 2} {m:ℕ} (P:LayerData D π m)
    (k:D.card=2*m+1) (size:D.card^2=2*Fintype.card G+1) (stable:reflectedPart D 0=D)
    (full:D+D=univ) (φ:G→+K) (onto:Function.Surjective φ) (odd:Odd (Fintype.card K)):
    (push φ (P.X+P.Y))^2+push (doubling _) (push φ (P.X+P.Y))=
      ((2*(m+1):ℕ):Mask K)+(2*((groupFiber φ 0).card:Mask K))*whole _:=by
  have law:=centered_projection D stable full (by omega) size φ onto (Or.inr (odd_kills_binary _ odd))
  dsimp only at law
  rw [P.sum,law,k]
  push_cast
  ring

#print axioms parity_data
#print axioms LayerData.project
end
end Green33FiniteDefectOne
