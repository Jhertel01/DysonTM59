import Core59
namespace TM59.Modules
open TM59.DYCP
theorem blankInit : Runs 2 (B 1 0 0) (B 12 0 1) := by
  exact .cons (b:=A 2 0 1) rfl (.cons rfl (.refl _))
theorem doubleTick (a r : Nat) : E (B 3 (U a) (J r)) (B 3 (U (a+2)) r) := by
  mv LB 3 1 0 4
  sweep leftScan 4 1 1 a
  mv RA 4 0 1 5
  sweep rightScan 5 1 1 a
  mv RB 5 0 1 3
  change E (B 3 (J (I a (J 0))) r) _
  rw [show I a (J 0)=U (a+1) from trail ..]; exact idE _
theorem doubleLoop (m a : Nat) : E (B 3 (U a) (U m)) (B 3 (U (a+2*m)) 0) := by
  induction m generalizing a with
  | zero => exact idE _
  | succ m ih =>
    apply transE (doubleTick a (U m))
    simpa only [show a+2*(m+1)=a+2+2*m by omega] using ih (a+2)
theorem doubleExit (a : Nat) : E (B 3 (U (a+1)) 0) (B 12 0 (U (a+1))) := by
  mv RB 3 0 0 6
  mv LB 6 0 0 6
  mv LA 6 0 0 6
  mv LA 6 1 1 2
  sweep leftScan 2 1 1 a
  mv RA 2 0 0 12
  change E (B 12 0 (I a (J 0))) _
  rw [show I a (J 0)=U (a+1) from trail ..]; exact idE _
/-- Rejection handoff to the next copying entry, for every positive saved length. -/
theorem dblx (m : Nat) (hm : 0<m) : E (B 3 0 (U m)) (B 12 0 (U (2*m))) := by
  apply transE (doubleLoop m 0)
  rw [Nat.zero_add,show 2*m=(2*m-1)+1 by omega]
  exact doubleExit _
end TM59.Modules
