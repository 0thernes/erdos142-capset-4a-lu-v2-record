/- SPDX-License-Identifier: Apache-2.0. AI-assisted verification, 24 December 2026. -/
import Lean
set_option autoImplicit false
set_option warningAsError true
namespace TripleCrown

abbrev Clause := Nat × Nat × Nat
def fails (u v c r h : Nat) : Bool := r != u && h != (v+c*r)%3
def cnt (cs : List Clause) (r h : Nat) : Nat :=
  (cs.filter fun x => fails x.1 x.2.1 x.2.2 r h).length

def min3 (a b c : Nat) : Nat := min a (min b c)
def max3 (a b c : Nat) : Nat := max a (max b c)
def rowMin (cs : List Clause) (r : Nat) : Nat :=
  min3 (cnt cs r 0) (cnt cs r 1) (cnt cs r 2)
def pack (a b c : Nat) : Nat := a + 32*b + 1024*c
def packedRow (cs : List Clause) (r : Nat) : Nat :=
  let a := cnt cs r 0
  let b := cnt cs r 1
  let c := cnt cs r 2
  let lo := min3 a b c
  let hi := max3 a b c
  pack lo (a+b+c-lo-hi) hi
def trueMin (cs : List Clause) : Nat :=
  min3 (rowMin cs 0) (rowMin cs 1) (rowMin cs 2)
def wrongMin (cs : List Clause) : Nat :=
  min3 (packedRow cs 0) (packedRow cs 1) (packedRow cs 2) % 32
def fixedMin (cs : List Clause) : Nat :=
  min3 (packedRow cs 0 % 32) (packedRow cs 1 % 32) (packedRow cs 2 % 32)

theorem unpack_low (a b c : Nat) (h : a < 32) : pack a b c % 32 = a := by
  simp only [pack]
  omega

theorem corrected_generic (a b c d e f g h i : Nat)
    (ha : a < 32) (hd : d < 32) (hg : g < 32) :
    min3 (pack a b c % 32) (pack d e f % 32) (pack g h i % 32) =
      min3 a d g := by
  rw [unpack_low a b c ha, unpack_low d e f hd, unpack_low g h i hg]

def badClauses : List Clause := [(0,0,0),(1,0,0),(2,0,1)]
theorem reachable_failure_table :
    (cnt badClauses 0 0, cnt badClauses 0 1, cnt badClauses 0 2) = (0,2,2) ∧
    (cnt badClauses 1 0, cnt badClauses 1 1, cnt badClauses 1 2) = (1,1,2) ∧
    (cnt badClauses 2 0, cnt badClauses 2 1, cnt badClauses 2 2) = (0,2,2) := by decide

theorem discount_extraction_counterexample :
    trueMin badClauses = 0 ∧ wrongMin badClauses = 1 ∧ fixedMin badClauses = 0 := by decide

end TripleCrown
