import Dimer
import Std.Tactic.BVDecide

namespace Dimer.Support48
open Lean.Grind
abbrev Word := BitVec 6
/-- Fold a nonnegative clockwise coordinate difference into [0,24]. -/
def fold48 (x y : Word) : Word := let d := y-x; if d ≤ 24 then d else 48-d

def differences (a b c d : Word) : List Word :=
  [1, fold48 0 a, fold48 0 b, fold48 0 c, fold48 0 d,
    fold48 1 a, fold48 1 b, fold48 1 c, fold48 1 d,
    fold48 a b, fold48 a c, fold48 a d, fold48 b c, fold48 b d, fold48 c d]

def required : List Word := [1,11,12,13,15,16,17,19,20,21]

def twice (v : Word) : List Word → Bool
  | [] => false
  | w::ws => if v == w then ws.contains v else twice v ws

/-- All required bins occur; outside bins can cancel only if they occur at least twice. -/
def screening (ds : List Word) : Bool :=
  required.all ds.contains && ds.all (fun v => required.contains v || twice v ds)

def survivors (a b c d : Word) : Prop :=
  (a=12 ∧ b=13 ∧ c=28 ∧ d=29) ∨
  (a=12 ∧ b=13 ∧ c=32 ∧ d=33) ∨
  (a=12 ∧ b=16 ∧ c=29 ∧ d=33) ∨
  (a=13 ∧ b=17 ∧ c=28 ∧ d=32) ∨
  (a=16 ∧ b=17 ∧ c=28 ∧ d=29) ∨
  (a=16 ∧ b=17 ∧ c=36 ∧ d=37) ∨
  (a=16 ∧ b=20 ∧ c=33 ∧ d=37) ∨
  (a=17 ∧ b=21 ∧ c=32 ∧ d=36) ∨
  (a=20 ∧ b=21 ∧ c=32 ∧ d=33) ∨
  (a=20 ∧ b=21 ∧ c=36 ∧ d=37)

/- The adjacent pair has been translated to 0,1. All 46 choose 4 tails are covered. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem sieve (a b c d : Word) (h₁ : 1 < a) (h₂ : a < b) (h₃ : b < c)
    (h₄ : c < d) (h₅ : d < 48) (keep : screening (differences a b c d) = true) :
    survivors a b c d := by
  unfold screening differences required fold48 at keep
  simp only [List.all_cons, List.all_nil, List.contains_cons, List.contains_nil, twice] at keep
  unfold survivors
  bv_check (config := { timeout := 240 }) "certificates/six.lrat"

end Dimer.Support48
