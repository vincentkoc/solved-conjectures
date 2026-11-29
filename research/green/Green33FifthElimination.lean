import Green33PairedCountParity

/-! A characteristic-five elimination for the two opposite
exceptions in the squared-deficit-two representation profile. -/
namespace Green33FifthDeficit

theorem fifth_elimination {R:Type} [CommRing R] [CharP R 5]
    (X N P A B J:R)
    (first:X^2=2*J-N+2*A+2*B) (second:N^2=2*J-P+2*A^2+2*B^2)
    (jj:J^2=J) (jn:J*N=2*J) (ja:J*A=J) (jb:J*B=J) (jx:J*X=2*J) (ab:A*B=1) :
    X*P=3*J+(X*N)*A+(X*N)*B+X*A^2+X*B^2+3*X-X^5 := by
  have fourth:X^4=14*J-P+6*A^2+6*B^2+8-4*N*(A+B) := by
    rw [show X^4=(X^2)^2 by ring,first]
    linear_combination 4*jj+second-4*jn+8*ja+8*jb+8*ab
  have raw : X*P=28*J+(-4)*(X*N)*A+(-4)*(X*N)*B+
      6*(X*A^2)+6*(X*B^2)+8*X-X^5 := by
    linear_combination X*fourth+14*jx
  have f : (5:R)=0:= CharP.cast_eq_zero R 5
  have a : (28:R)=3:=by linear_combination 5*f
  have b : (-4:R)=1:=by linear_combination -f
  have c : (6:R)=1:=by linear_combination f
  have d : (8:R)=3:=by linear_combination f
  simpa only [a,b,c,d,one_mul] using raw

#print axioms fifth_elimination
end Green33FifthDeficit
