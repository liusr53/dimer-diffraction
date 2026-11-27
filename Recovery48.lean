import Support48

namespace Dimer.Support48
open Lean.Grind
variable {K : Type} [Field K]

/-- Amplitude-weighted unordered pairs in the same order as differences. -/
def entries (a b c d : Word) (w : Fin 6 → K) : List (Word × K) :=
  [(1, w 0 * w 1),
   (fold48 0 a, w 0 * w 2),
   (fold48 0 b, w 0 * w 3),
   (fold48 0 c, w 0 * w 4),
   (fold48 0 d, w 0 * w 5),
   (fold48 1 a, w 1 * w 2),
   (fold48 1 b, w 1 * w 3),
   (fold48 1 c, w 1 * w 4),
   (fold48 1 d, w 1 * w 5),
   (fold48 a b, w 2 * w 3),
   (fold48 a c, w 2 * w 4),
   (fold48 a d, w 2 * w 5),
   (fold48 b c, w 3 * w 4),
   (fold48 b d, w 3 * w 5),
   (fold48 c d, w 4 * w 5)]

def total (v : Word) : List (Word × K) → K
  | [] => 0
  | (k,z)::ps => (if v=k then z else 0) + total v ps

def bins (a b c d : Word) (w : Fin 6 → K) (v : Word) := total v (entries a b c d w)

private theorem absent (v : Word) (ps : List (Word × K))
    (h : (ps.map Prod.fst).contains v = false) : total v ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,z⟩ := p
    simp at h
    simp [total,h.1,ih (by simpa using h.2),AddCommMonoid.zero_add]

private theorem singleton_nonzero (v : Word) (ps : List (Word × K))
    (nz : ∀ p ∈ ps, p.2 ≠ 0) (hit : (ps.map Prod.fst).contains v = true)
    (once : twice v (ps.map Prod.fst) = false) : total v ps ≠ 0 := by
  induction ps with
  | nil => simp at hit
  | cons p ps ih =>
    obtain ⟨k,z⟩ := p
    by_cases eq : v=k
    · subst k
      have tail : (ps.map Prod.fst).contains v = false := by simpa [twice] using once
      simpa [total,absent v ps tail,AddCommMonoid.add_zero] using nz (v,z) (by simp)
    · have tail := ih (fun p hp => nz p (by simp [hp]))
      have ht : (ps.map Prod.fst).contains v = true := by simpa [eq] using hit
      have ot : twice v (ps.map Prod.fst) = false := by simpa [twice,eq] using once
      simpa [total,eq,AddCommMonoid.zero_add] using tail ht ot

/-- Exact nonzero-bin information implies the combinatorial screen, allowing signed cancellations. -/
theorem screen_from_data (ps : List (Word × K)) (nz : ∀ p ∈ ps, p.2 ≠ 0)
    (active : ∀ v ∈ required, total v ps ≠ 0)
    (silent : ∀ v, v ∉ required → total v ps = 0) :
    screening (ps.map Prod.fst) = true := by
  unfold screening
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro v hv
    cases h : (ps.map Prod.fst).contains v with
    | false => exact (active v hv (absent v ps h)).elim
    | true => rfl
  · apply List.all_eq_true.mpr
    intro v hv
    by_cases r : v ∈ required
    · simp [r]
    · have hit : (ps.map Prod.fst).contains v = true := by simpa using hv
      cases t : twice v (ps.map Prod.fst) with
      | false => exact (singleton_nonzero v ps nz hit t (silent v r)).elim
      | true => simp

def discriminates (f : Word → K) : Prop :=
  f 11 * f 19 ≠ f 12 * f 20 ∧ f 13 * f 21 ≠ f 12 * f 20

def targetOrbit (a b c d : Word) : Prop :=
  (a=12 ∧ b=13 ∧ c=28 ∧ d=29) ∨
  (a=12 ∧ b=13 ∧ c=32 ∧ d=33) ∨
  (a=16 ∧ b=17 ∧ c=28 ∧ d=29) ∨
  (a=16 ∧ b=17 ∧ c=36 ∧ d=37) ∨
  (a=20 ∧ b=21 ∧ c=32 ∧ d=33) ∨
  (a=20 ∧ b=21 ∧ c=36 ∧ d=37)

/-- Recovery among six nonzero sites from their measured coefficients, after anchoring a unit gap. -/
theorem recover_support (a b c d : Word) (w : Fin 6 → K) (wn : ∀ i, w i ≠ 0)
    (h₁ : 1 < a) (h₂ : a < b) (h₃ : b < c) (h₄ : c < d) (h₅ : d < 48)
    (active : ∀ v ∈ required, bins a b c d w v ≠ 0)
    (silent : ∀ v, v ∉ required → bins a b c d w v = 0)
    (sep : discriminates (bins a b c d w)) : targetOrbit a b c d := by
  have nz (i j : Fin 6) : w i * w j ≠ 0 :=
    fun h => (Field.of_mul_eq_zero h).elim (wn i) (wn j)
  have allnz : ∀ p ∈ entries a b c d w, p.2 ≠ 0 := by
    intro p hp
    simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply nz
  have keep := screen_from_data (entries a b c d w) allnz active silent
  change screening (differences a b c d) = true at keep
  have survived := sieve a b c d h₁ h₂ h₃ h₄ h₅ keep
  unfold survivors at survived
  rcases survived with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals first | (unfold targetOrbit; decide) | (exfalso; simp (config := {decide := true}) [discriminates, bins, entries, total, fold48, AddCommMonoid.zero_add, AddCommMonoid.add_zero] at sep <;> grind)

/-- A five-site candidate cannot cover the ten active lags, even before amplitudes enter. -/
theorem no_five (a b c : Word) (h₁ : 1 < a) (h₂ : a < b) (h₃ : b < c) (h₄ : c < 48) :
    ¬ required.all ([1,fold48 0 a,fold48 0 b,fold48 0 c,fold48 1 a,fold48 1 b,
       fold48 1 c,fold48 a b,fold48 a c,fold48 b c] : List Word).contains = true := by
  simp only [required,List.all_cons,List.all_nil,List.contains_cons,List.contains_nil,fold48]
  bv_check "certificates/five.lrat"

end Dimer.Support48
