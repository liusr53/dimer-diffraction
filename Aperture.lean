import Dimer

namespace Dimer.Aperture
open Lean.Grind
variable {K : Type} [Field K]
abbrev Three (K : Type) := Signal (Fin 3) K

/-- Ordered sites in a cell of period 12q. -/
def sites (q : Nat) (x : Three K) : List (Nat × K) :=
  [(0,x.left 0), (1,x.right 0), (3*q,x.left 1), (3*q+1,x.right 1),
    (7*q,x.left 2), (7*q+1,x.right 2)]

/-- For 0 < d < N/2 each unordered pair contributes once precisely when its
forward or backward cyclic separation is d. Sites must be in increasing order. -/
def lagPairs (N d : Nat) : List (Nat × K) → K
  | [] => 0
  | (p,v)::rest =>
    (rest.map (fun (r,w) => if r = p+d ∨ r+d = p+N then v*w else 0)).foldr (·+·) 0
      + lagPairs N d rest

def lag (q d : Nat) (x : Three K) := lagPairs (12*q) d (sites q x)

def sideMask (i j : Fin 3) : Prop :=
  (i=0 ∧ j=1) ∨ (i=2 ∧ j=1) ∨ (i=2 ∧ j=0) ∨ (i=1 ∧ j=0) ∨ (i=1 ∧ j=2)
def centreMask (i j : Fin 3) : Prop :=
  (i=0 ∧ j=1) ∨ (i=1 ∧ j=2) ∨ (i=0 ∧ j=2)

def observed (q : Nat) : List Nat :=
  [3*q+1,4*q-1,5*q+1,3*q-1,4*q+1,3*q,4*q,5*q]

private theorem three (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by omega

private theorem side_spans : SideConnected sideMask 0 := by
  intro P Q edge root i
  have h01 := edge 0 1 (by unfold sideMask; decide)
  have h21 := edge 2 1 (by unfold sideMask; decide)
  have h20 := edge 2 0 (by unfold sideMask; decide)
  have h10 := edge 1 0 (by unfold sideMask; decide)
  have h12 := edge 1 2 (by unfold sideMask; decide)
  rcases three i with h | h | h <;> subst i <;> grind only

private theorem centre_spans : Connected centreMask 0 := by
  intro P edge root i
  have h01 := edge 0 1 (by unfold centreMask; decide)
  have h12 := edge 1 2 (by unfold centreMask; decide)
  rcases three i with h | h | h <;> subst i <;> grind only

private theorem centre_odd : Odd centreMask := by
  intro ⟨P,flip⟩
  have h01 := flip 0 1 (by unfold centreMask; decide)
  have h12 := flip 1 2 (by unfold centreMask; decide)
  have h02 := flip 0 2 (by unfold centreMask; decide)
  grind only

private theorem incident : ∀ i, (∃ j, sideMask i j) ∧ (∃ j, sideMask j i) := by
  intro i
  rcases three i with h | h | h <;> subst i
  · exact ⟨⟨1, by unfold sideMask; decide⟩, ⟨1, by unfold sideMask; decide⟩⟩
  · exact ⟨⟨0, by unfold sideMask; decide⟩, ⟨0, by unfold sideMask; decide⟩⟩
  · exact ⟨⟨1, by unfold sideMask; decide⟩, ⟨1, by unfold sideMask; decide⟩⟩

/-- Re-evaluate the unordered pair sum symbolically for a specified lag. -/
local macro "extract_lag" : tactic =>
  `(tactic| (simp (disch := omega) only [lag, sites, lagPairs, List.map, List.foldr, side, middle,
       ite_eq_left, ite_eq_right] <;> grind))

theorem coefficients (q : Nat) (hq : 4 ≤ q) (x : Three K) :
    lag q (3*q+1) x = side x 0 1 ∧ lag q (4*q-1) x = side x 2 1 ∧
    lag q (5*q+1) x = side x 2 0 ∧ lag q (3*q-1) x = side x 1 0 ∧
    lag q (4*q+1) x = side x 1 2 ∧ lag q (3*q) x = middle x 0 1 ∧
    lag q (4*q) x = middle x 1 2 ∧ lag q (5*q) x = middle x 0 2 := by
  repeat' apply And.intro
  all_goals extract_lag

/-- A theorem on actual cyclic lag sums for every q ≥ 4 and all amplitude values. -/
theorem eight_lags (q : Nat) (hq : 4 ≤ q) (x y : Three K) (hx : Nonzero x)
    (same : ∀ d ∈ observed q, lag q d x = lag q d y) : Compatible x y := by
  obtain ⟨x1,x2,x3,x4,x5,x6,x7,x8⟩ := coefficients q hq x
  obtain ⟨y1,y2,y3,y4,y5,y6,y7,y8⟩ := coefficients q hq y
  have v1 := same (3*q+1) (by simp [observed])
  have v2 := same (4*q-1) (by simp [observed])
  have v3 := same (5*q+1) (by simp [observed])
  have v4 := same (3*q-1) (by simp [observed])
  have v5 := same (4*q+1) (by simp [observed])
  have v6 := same (3*q) (by simp [observed])
  have v7 := same (4*q) (by simp [observed])
  have v8 := same (5*q) (by simp [observed])
  apply classify x y hx sideMask centreMask 0 side_spans incident centre_spans centre_odd
  · intro i j e
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> grind only
  · intro i j e
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> grind only

end Dimer.Aperture
