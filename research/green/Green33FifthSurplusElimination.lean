import Green33FifthMaskTransport

/-! The two opposite surplus sites give a fifth-power relation for
every size residue. The central coefficient keeps track of parity. -/
namespace Green33CrossDilation

theorem general_fifth_elimination {R:Type} [CommRing R] [CharP R 5] (X N P A B J k q e:R)
    (first:X^2=2*J-N+(k+e-2)+2*A+2*B)
    (second:N^2=2*J-P+(k+e-2)+2*A^2+2*B^2)
    (size:k^2=2*q+2+e)
    (jj:J^2=q*J) (jn:J*N=k*J) (ja:J*A=J) (jb:J*B=J) (jx:J*X=k*J) (ab:A*B=1) :
    let L:=k+e-2
    X*P=2*k*(k^2+e+3)*J+(4+3*(k+e))*(X*N)+(X*N)*A+(X*N)*B+
      (L^2+8+L)*X+4*L*(X*A)+4*L*(X*B)+6*(X*A^2)+6*(X*B^2)-X^5 := by
  let L:=k+e-2
  have fourth:X^4=(4*q+4*e+10)*J-P+(L^2+8+L)+4*L*(A+B)+6*(A^2+B^2)-
      2*L*N-4*N*(A+B):=by
    dsimp only [L]
    rw [show X^4=(X^2)^2 by ring,first]
    linear_combination 4*jj+second-4*jn+8*ja+8*jb+8*ab
  have five:(5:R)=0:=CharP.cast_eq_zero R 5
  dsimp only [L] at fourth ⊢
  linear_combination X*fourth+(4*q+4*e+10)*jx-2*k*J*size-
    ((k+e)*(X*N)+(X*N)*A+(X*N)*B)*five

#print axioms general_fifth_elimination
end Green33CrossDilation
