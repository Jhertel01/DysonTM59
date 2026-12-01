import DYCP
namespace TM59.Modules
open TM59.DYCP TuringMachine59
abbrev E (a b : Cfg) := ∃ t, Runs t a b
theorem idE (a : Cfg) : E a a := ⟨0,.refl a⟩
theorem transE (h : E a b) (g : E b c) : E a c := by
  obtain ⟨i,u⟩ := h; obtain ⟨j,v⟩ := g; exact ⟨_,join u v⟩
theorem nextE (h : step a = some b) : E a b := ⟨_,single h⟩
def rep (b : Nat) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => bit b (rep b k x)
abbrev I := rep 1
abbrev Z := rep 0
abbrev U (m : Nat) := I m 0
abbrev O := bit 0
abbrev J := bit 1
theorem trail (b k x : Nat) : rep b k (bit b x) = rep b (k+1) x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (bit b) ih
theorem reps (b a c x : Nat) : rep b a (rep b c x) = rep b (c+a) x := by
  induction a with
  | zero => rfl
  | succ a ih => exact congrArg (bit b) ih
theorem iis (a c x : Nat) : I a (I c x)=I (c+a) x := reps _ _ _ _
theorem zzs (a c x : Nat) : Z a (Z c x)=Z (c+a) x := reps _ _ _ _
theorem ui (a c : Nat) : I a (U c)=U (c+a) := reps _ _ _ _
theorem z0 (k : Nat) : Z k 0=0 := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg O ih
theorem unary (k : Nat) : U k = 2^k-1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 2*U k+1=2^(k+1)-1
    rw [ih,Nat.pow_succ]; have := Nat.pow_pos (n:=k) (by decide : 0 < 2); omega
theorem valI (k x : Nat) : I k x+1 = 2^k*(x+1) := by
  induction k with
  | zero => simp [I,rep]
  | succ k ih =>
    change (2*I k x+1)+1=_
    rw [Nat.pow_succ,Nat.mul_right_comm,← ih]; omega
theorem tape (b w r : Nat) (hb : b ≤ 1) (hw : w ≤ 1) :
    TapeNumber.readSymbol (bit b r) = b ∧ TapeNumber.writeSymbol (bit b r) w = bit w r := by
  have h : b=0 ∨ b=1 := by omega
  have g : w=0 ∨ w=1 := by omega
  rcases h with h|h <;> rcases g with g|g <;> subst b <;> subst w <;>
    simp [TapeNumber.readSymbol,TapeNumber.writeSymbol,bit,Nat.add_mod]
theorem LB (h : tm59_transition q b = some (w,Dir.L,p)) (hb : b≤1) (hw : w≤1) :
    E (B q l (bit b r)) (A p l (bit w r)) := by
  apply nextE
  simp [step,B,A,(tape b w r hb hw).1,h,(tape b w r hb hw).2,TapeNumber.moveLeft,Nat.mul_comm]
theorem RB (h : tm59_transition q b = some (w,Dir.R,p)) (hb : b≤1) (hw : w≤1) :
    E (B q l (bit b r)) (B p (bit w l) r) := by
  apply nextE
  simp [step,B,(tape b w r hb hw).1,h,(tape b w r hb hw).2,TapeNumber.moveRight]
  unfold bit; constructor <;> omega
theorem chart59 (hb : b≤1) : A q (bit b x) y = B q x (bit b y) := by
  simp [A,B,bit]; omega
theorem LA (h : tm59_transition q b = some (w,Dir.L,p)) (hb : b≤1) (hw : w≤1) :
    E (A q (bit b x) y) (A p x (bit w y)) := by rw [chart59 hb]; exact LB h hb hw
theorem RA (h : tm59_transition q b = some (w,Dir.R,p)) (hb : b≤1) (hw : w≤1) :
    E (A q (bit b x) y) (B p (bit w x) y) := by rw [chart59 hb]; exact RB h hb hw
theorem rightScan (h : tm59_transition q b = some (w,Dir.R,q)) (hb : b≤1) (hw : w≤1)
    (k l r : Nat) : E (B q l (rep b k r)) (B q (rep w k l) r) := by
  induction k generalizing l with
  | zero => exact idE _
  | succ k ih => rw [← trail w k l]; exact transE (RB h hb hw) (ih _)
theorem leftScan (h : tm59_transition q b = some (w,Dir.L,q)) (hb : b≤1) (hw : w≤1)
    (k l r : Nat) : E (A q (rep b k l) r) (A q l (rep w k r)) := by
  induction k generalizing r with
  | zero => exact idE _
  | succ k ih => rw [← trail w k r]; exact transE (LA h hb hw) (ih _)
-- Every instruction below is checked against a literal TM59 table row by rfl.
macro "mv " f:ident q:num b:num w:num p:num : tactic =>
  `(tactic| first
    | apply transE ($f (q:=$q) (b:=$b) (w:=$w) (p:=$p) rfl (by decide) (by decide))
    | apply transE ($f (q:=$q) (b:=$b) (w:=$w) (p:=$p) (x:=0) rfl (by decide) (by decide))
    | apply transE ($f (q:=$q) (b:=$b) (w:=$w) (p:=$p) (r:=0) rfl (by decide) (by decide)))
macro "sweep " f:ident q:num b:num w:num k:term:max : tactic =>
  `(tactic| apply transE ($f (q:=$q) (b:=$b) (w:=$w) rfl (by decide) (by decide) $k _ _))
end TM59.Modules
