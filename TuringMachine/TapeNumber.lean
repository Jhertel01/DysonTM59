import TuringMachine.Types
open TuringMachine
namespace TapeNumber

-- Read current symbol (LSB of RTN).
-- RTN encodes: bit 0 = current cell, bit 1 = first cell to the right, etc.
def readSymbol (rtn : Nat) : Nat :=
  rtn % 2

-- Write symbol to current cell (change only the LSB of RTN).
def writeSymbol (rtn : Nat) (sym : Nat) : Nat :=
  if sym == 0 then
    if rtn % 2 == 0 then rtn else rtn - 1
  else
    if rtn % 2 == 1 then rtn else rtn + 1

-- Move head left: the new current cell is the LSB of LTN (closest left cell).
-- The old RTN is shifted up by one bit and the new current cell placed at bit 0.
def moveLeft (ltn rtn : Nat) : Nat × Nat :=
  let ltn_lsb := ltn % 2
  let new_ltn := ltn / 2
  let new_rtn := rtn * 2 + ltn_lsb
  (new_ltn, new_rtn)

-- Move head right: the new current cell is the old RTN's bit 1.
-- The old current cell (RTN's LSB) is prepended to LTN.
def moveRight (ltn rtn : Nat) : Nat × Nat :=
  let rtn_lsb := rtn % 2
  let new_rtn := rtn / 2
  let new_ltn := ltn * 2 + rtn_lsb
  (new_ltn, new_rtn)
end TapeNumber
