namespace TuringMachine

-- State: 0 = HALT, 1-59 = active states
abbrev State := Nat

-- Symbol: tape alphabet {0, 1}
inductive Sym : Type where
  | zero : Sym
  | one : Sym
  deriving DecidableEq

-- Direction: head movement
inductive Dir : Type where
  | L : Dir   -- Move Left
  | R : Dir   -- Move Right
  
  deriving DecidableEq

-- Transition: (write_symbol, direction, next_state)
structure Trans where
  write : Sym
  move : Dir
  next : State

end TuringMachine