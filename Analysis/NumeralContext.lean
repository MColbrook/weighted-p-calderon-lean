module

public import Mathlib
public import Mathlib.Data.Nat.Init

/-!
Named, kernel-proved numeral instances shared by the independent contract and
the proof library. They prevent module-local auxiliary numeral proof names from
colliding during Lean Comparator's cross-module definition comparison.
-/

@[expose] public section

namespace WeightedCalderon.NumeralContext

instance (priority := 10000) atLeastTwo2 : Nat.AtLeastTwo 2 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo3 : Nat.AtLeastTwo 3 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo4 : Nat.AtLeastTwo 4 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo5 : Nat.AtLeastTwo 5 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo6 : Nat.AtLeastTwo 6 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo7 : Nat.AtLeastTwo 7 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo8 : Nat.AtLeastTwo 8 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo9 : Nat.AtLeastTwo 9 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo10 : Nat.AtLeastTwo 10 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo11 : Nat.AtLeastTwo 11 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo12 : Nat.AtLeastTwo 12 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo13 : Nat.AtLeastTwo 13 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo14 : Nat.AtLeastTwo 14 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo15 : Nat.AtLeastTwo 15 := ⟨by decide⟩
instance (priority := 10000) atLeastTwo16 : Nat.AtLeastTwo 16 := ⟨by decide⟩
instance (priority := 10000) neZero1 : NeZero 1 := ⟨by decide⟩
instance (priority := 10000) neZero2 : NeZero 2 := ⟨by decide⟩
instance (priority := 10000) neZero3 : NeZero 3 := ⟨by decide⟩
instance (priority := 10000) neZero4 : NeZero 4 := ⟨by decide⟩
instance (priority := 10000) neZero5 : NeZero 5 := ⟨by decide⟩
instance (priority := 10000) neZero6 : NeZero 6 := ⟨by decide⟩
instance (priority := 10000) neZero7 : NeZero 7 := ⟨by decide⟩
instance (priority := 10000) neZero8 : NeZero 8 := ⟨by decide⟩
instance (priority := 10000) neZero9 : NeZero 9 := ⟨by decide⟩
instance (priority := 10000) neZero10 : NeZero 10 := ⟨by decide⟩
instance (priority := 10000) neZero11 : NeZero 11 := ⟨by decide⟩
instance (priority := 10000) neZero12 : NeZero 12 := ⟨by decide⟩
instance (priority := 10000) neZero13 : NeZero 13 := ⟨by decide⟩
instance (priority := 10000) neZero14 : NeZero 14 := ⟨by decide⟩
instance (priority := 10000) neZero15 : NeZero 15 := ⟨by decide⟩
instance (priority := 10000) neZero16 : NeZero 16 := ⟨by decide⟩

end WeightedCalderon.NumeralContext
