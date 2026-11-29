import Green33TilingDilation

/-! A direct tiling with one factor concentrated in a quotient makes
the other factor equidistributed in that quotient. -/
namespace Green33TilingObstruction
open Finset
open scoped Classical

noncomputable def fiberMass {X K:Type*} [Fintype X] (f:X→K) (z:K):ℕ:=
  ∑ x, if f x=z then 1 else 0

theorem card_fiberMass {X K:Type*} [Fintype X] (f:X→K) (z:K):
    Fintype.card {x:X // f x=z}=fiberMass f z := by
  simp only [Fintype.card_subtype,fiberMass,sum_boole,Nat.cast_id]

variable {G K:Type*} [AddCommGroup G] [Fintype G] [AddCommGroup K]

theorem quotient_mass (π:G→+K) (onto:Function.Surjective π) (s t:K):
    fiberMass π s=fiberMass π t := by
  obtain ⟨g,shift⟩:=onto (t-s)
  let e:=Equiv.addLeft g
  calc
    _ = ∑ x:G, if π (e x)=t then 1 else 0 := by
      apply sum_congr rfl;intro x _
      change _ = if π (g+x)=t then _ else _
      simp [map_add,shift,sub_eq_zero,show t-s+π x=t+(π x-s) by abel]
    _ = _ := Equiv.sum_comp e (fun x:G=>if π x=t then (1:ℕ) else 0)

theorem tiling_fiber (π:G→+K) (onto:Function.Surjective π) (A B:Finset G) (tile:direct A B)
    (a₀:K) (one:∀ a∈A,π a=a₀) (s t:K) :
    fiberMass π s=A.card*fiberMass (fun b:B=>π b) t := by
  let f (v:A×B):G:=(v.1:G)+(v.2:G)
  let e:=Equiv.ofBijective f tile
  calc
    _ = fiberMass π (a₀+t) := quotient_mass π onto _ _
    _ = ∑ v:A×B, if π (f v)=a₀+t then 1 else 0 := (Equiv.sum_comp e (fun x:G=>if π x=a₀+t then (1:ℕ) else 0)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [f,map_add,one _ (Subtype.property _),add_right_inj,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,fiberMass,Nat.cast_id]

theorem same_fiber (π:G→+K) (onto:Function.Surjective π) (A B:Finset G) (tile:direct A B)
    (a₀:K) (one:∀ a∈A,π a=a₀) (s t:K) :
    fiberMass (fun b:B=>π b) s=fiberMass (fun b:B=>π b) t := by
  obtain ⟨v,_⟩:=tile.surjective 0
  apply Nat.eq_of_mul_eq_mul_left (card_pos.mpr ⟨v.1,v.1.property⟩ : 0<A.card)
  exact (tiling_fiber π onto A B tile a₀ one 0 s).symm.trans (tiling_fiber π onto A B tile a₀ one 0 t)

theorem square_fiber (π:G→+K) (onto:Function.Surjective π) (A B:Finset G) (tile:direct A B)
    (a₀:K) (one:∀ a∈A,π a=a₀) (size:A.card=B.card) (z:K):
    fiberMass (fun v:B×B=>π ((v.1:G)+(v.2:G))) z=fiberMass π z := by
  rw [tiling_fiber π onto A B tile a₀ one z z,size]
  unfold fiberMass
  rw [Fintype.sum_prod_type]
  have fiber (b:B):(∑ c:B,if π ((b:G)+(c:G))=z then 1 else 0)=fiberMass (fun c:B=>π c) z:=by
    rw [←same_fiber π onto A B tile a₀ one (z-π b) z]
    apply sum_congr rfl;intro c _
    simp only [map_add,eq_sub_iff_add_eq,add_comm (π (c:G)) (π (b:G))]
  calc
    _ = ∑ _b:B,fiberMass (fun c:B=>π c) z := sum_congr rfl (fun b _=>fiber b)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul];rfl

#print axioms tiling_fiber
#print axioms square_fiber
end Green33TilingObstruction
