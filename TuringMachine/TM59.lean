namespace TuringMachine59

-- Head movement direction
inductive Dir : Type
  | L : Dir
  | R : Dir

-- ---------------------------------------------------------------------------
-- TM59 transition function (tape-number variant)
-- Source: TM59.txt — 59 states and state 0, 2 symbols {0, 1}.
-- Symbols are Nat: 0 = blank, 1 = marked.
-- Returns: some (write, direction, nextState), or  none.
-- States are 1-indexed.  nextState = 0 is treated as HALT.
-- ---------------------------------------------------------------------------
def tm59_transition (q : Nat) (s : Nat) : Option (Nat × Dir × Nat) :=
  match q, s with
  -- State 1
  | 1,  0 => some (1, Dir.L, 2)
  | 1,  1 => some (0, Dir.L, 56)
  -- State 2
  | 2,  0 => some (0, Dir.R, 12)
  | 2,  1 => some (1, Dir.L, 2)
  -- State 3
  | 3,  0 => some (0, Dir.R, 6)
  | 3,  1 => some (0, Dir.L, 4)
  -- State 4
  | 4,  0 => some (1, Dir.R, 5)
  | 4,  1 => some (1, Dir.L, 4)
  -- State 5
  | 5,  0 => some (1, Dir.R, 3)
  | 5,  1 => some (1, Dir.R, 5)
  -- State 6
  | 6,  0 => some (0, Dir.L, 6)
  | 6,  1 => some (1, Dir.L, 2)
  -- State 7
  | 7,  0 => some (0, Dir.R, 8)
  | 7,  1 => some (0, Dir.R, 7)
  -- State 8
  | 8,  0 => some (0, Dir.R, 8)
  | 8,  1 => some (1, Dir.L, 9)
  -- State 9
  | 9,  0 => some (0, Dir.R, 3)
  | 9,  1 => none
  -- State 10
  | 10, 0 => some (0, Dir.L, 10)
  | 10, 1 => some (1, Dir.L, 11)
  -- State 11
  | 11, 0 => some (0, Dir.R, 22)
  | 11, 1 => some (1, Dir.L, 11)
  -- State 12
  | 12, 0 => some (0, Dir.L, 17)
  | 12, 1 => some (0, Dir.L, 13)
  -- State 13
  | 13, 0 => some (0, Dir.L, 14)
  | 13, 1 => some (1, Dir.L, 13)
  -- State 14
  | 14, 0 => some (1, Dir.R, 15)
  | 14, 1 => some (1, Dir.L, 14)
  -- State 15
  | 15, 0 => some (0, Dir.R, 16)
  | 15, 1 => some (1, Dir.R, 15)
  -- State 16
  | 16, 0 => some (1, Dir.R, 12)
  | 16, 1 => some (1, Dir.R, 16)
  -- State 17
  | 17, 0 => some (0, Dir.L, 18)
  | 17, 1 => some (1, Dir.L, 17)
  -- State 18
  | 18, 0 => some (0, Dir.R, 29)
  | 18, 1 => some (0, Dir.L, 19)
  -- State 19
  | 19, 0 => some (0, Dir.L, 21)
  | 19, 1 => some (0, Dir.L, 20)
  -- State 20
  | 20, 0 => some (1, Dir.L, 21)
  | 20, 1 => some (1, Dir.L, 20)
  -- State 21
  | 21, 0 => some (1, Dir.L, 18)
  | 21, 1 => none
  -- State 22
  | 22, 0 => some (0, Dir.R, 28)
  | 22, 1 => some (0, Dir.R, 23)
  -- State 23
  | 23, 0 => some (0, Dir.R, 7)
  | 23, 1 => some (0, Dir.R, 24)
  -- State 24
  | 24, 0 => some (0, Dir.R, 7)
  | 24, 1 => some (0, Dir.R, 25)
  -- State 25
  | 25, 0 => some (0, Dir.R, 7)
  | 25, 1 => some (0, Dir.R, 26)
  -- State 26
  | 26, 0 => some (1, Dir.L, 27)
  | 26, 1 => some (1, Dir.R, 26)
  -- State 27
  | 27, 0 => some (0, Dir.R, 7)
  | 27, 1 => some (0, Dir.L, 11)
  -- State 28
  | 28, 0 => some (1, Dir.R, 0)
  | 28, 1 => some (1, Dir.R, 11)
  -- State 29
  | 29, 0 => some (0, Dir.R, 30)
  | 29, 1 => some (1, Dir.R, 29)
  -- State 30
  | 30, 0 => some (1, Dir.R, 31)
  | 30, 1 => some (0, Dir.L, 45)
  -- State 31
  | 31, 0 => some (1, Dir.L, 53)
  | 31, 1 => some (0, Dir.R, 54)
  -- State 32
  | 32, 0 => some (0, Dir.R, 42)
  | 32, 1 => some (0, Dir.L, 33)
  -- State 33
  | 33, 0 => some (1, Dir.R, 32)
  | 33, 1 => some (0, Dir.L, 34)
  -- State 34
  | 34, 0 => some (1, Dir.R, 33)
  | 34, 1 => some (0, Dir.L, 35)
  -- State 35
  | 35, 0 => some (1, Dir.R, 34)
  | 35, 1 => some (0, Dir.L, 36)
  -- State 36
  | 36, 0 => some (1, Dir.R, 35)
  | 36, 1 => some (0, Dir.L, 37)
  -- State 37
  | 37, 0 => some (1, Dir.R, 36)
  | 37, 1 => some (0, Dir.L, 38)
  -- State 38
  | 38, 0 => some (1, Dir.R, 37)
  | 38, 1 => some (0, Dir.L, 39)
  -- State 39
  | 39, 0 => some (1, Dir.R, 38)
  | 39, 1 => some (0, Dir.L, 40)
  -- State 40
  | 40, 0 => some (1, Dir.R, 39)
  | 40, 1 => some (0, Dir.L, 41)
  -- State 41
  | 41, 0 => some (1, Dir.R, 40)
  | 41, 1 => some (1, Dir.L, 32)
  -- State 42
  | 42, 0 => some (0, Dir.R, 59)
  | 42, 1 => some (1, Dir.L, 43)
  -- State 43
  | 43, 0 => some (0, Dir.L, 44)
  | 43, 1 => none
  -- State 44
  | 44, 0 => some (0, Dir.R, 30)
  | 44, 1 => some (1, Dir.L, 44)
  -- State 45
  | 45, 0 => some (1, Dir.L, 46)
  | 45, 1 => none
  -- State 46
  | 46, 0 => some (1, Dir.L, 47)
  | 46, 1 => some (1, Dir.L, 46)
  -- State 47
  | 47, 0 => some (1, Dir.L, 48)
  | 47, 1 => none
  -- State 48
  | 48, 0 => some (1, Dir.L, 49)
  | 48, 1 => some (0, Dir.L, 10)
  -- State 49
  | 49, 0 => some (1, Dir.L, 50)
  | 49, 1 => none
  -- State 50
  | 50, 0 => some (1, Dir.L, 51)
  | 50, 1 => none
  -- State 51
  | 51, 0 => some (1, Dir.L, 52)
  | 51, 1 => none
  -- State 52
  | 52, 0 => some (1, Dir.L, 31)
  | 52, 1 => none
  -- State 53
  | 53, 0 => some (1, Dir.R, 29)
  | 53, 1 => some (1, Dir.L, 58)
  -- State 54
  | 54, 0 => some (0, Dir.R, 54)
  | 54, 1 => some (1, Dir.R, 55)
  -- State 55
  | 55, 0 => some (0, Dir.L, 1)
  | 55, 1 => some (1, Dir.L, 53)
  -- State 56
  | 56, 0 => some (0, Dir.L, 56)
  | 56, 1 => some (1, Dir.R, 57)
  -- State 57
  | 57, 0 => some (1, Dir.R, 54)
  | 57, 1 => none
  -- State 58
  | 58, 0 => some (0, Dir.L, 58)
  | 58, 1 => some (0, Dir.L, 33)
  -- State 59
  | 59, 0 => some (0, Dir.R, 59)
  | 59, 1 => some (0, Dir.R, 48)
  | _, _ => none
end TuringMachine59
