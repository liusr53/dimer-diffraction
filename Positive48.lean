import Recovery48

namespace Dimer.Support48
open Std Lean.Grind
variable {K : Type} [Field K]

def baseline (w : Fin 6 → K) := bins 12 13 28 29 w

private theorem target_entries (w : Fin 6 → K) :
    entries 12 13 28 29 w = [(1, w 0 * w 1),
      (12, w 0 * w 2),
      (13, w 0 * w 3),
      (20, w 0 * w 4),
      (19, w 0 * w 5),
      (11, w 1 * w 2),
      (12, w 1 * w 3),
      (21, w 1 * w 4),
      (20, w 1 * w 5),
      (1, w 2 * w 3),
      (16, w 2 * w 4),
      (17, w 2 * w 5),
      (15, w 3 * w 4),
      (16, w 3 * w 5),
      (1, w 4 * w 5)] := by rfl

theorem off_target (w : Fin 6 → K) {v : Word} (h : v ∉ required) : baseline w v = 0 := by
  simp [required] at h
  simp only [baseline,bins,target_entries]
  simp_all [total,AddCommMonoid.zero_add]

theorem orbit_geometry {a b c d : Word} (h : targetOrbit a b c d) :
    ∃ (offset : Nat) (reverse : Bool), offset < 48 ∧
      ∀ n : Nat, n ∈ ([0,1,12,13,28,29] : List Nat).map (fun p =>
        (offset + (if reverse then 48-p else p)) % 48) ↔ n ∈
        [0,1,a.toNat,b.toNat,c.toNat,d.toNat] := by
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · exact ⟨0,false,by decide,by intro n; simp [List.map] <;> omega⟩
  · exact ⟨13,true,by decide,by intro n; simp [List.map] <;> omega⟩
  · exact ⟨29,true,by decide,by intro n; simp [List.map] <;> omega⟩
  · exact ⟨36,false,by decide,by intro n; simp [List.map] <;> omega⟩
  · exact ⟨20,false,by decide,by intro n; simp [List.map] <;> omega⟩
  · exact ⟨1,true,by decide,by intro n; simp [List.map] <;> omega⟩

/-- Two residuals vanish on the rival shapes. Their displayed sums are strictly positive
on the positive orthant and are nonzero polynomials over the reals. -/
theorem residuals (w : Fin 6 → K) :
    let a := w 0; let b := w 1; let c := w 2; let d := w 3; let e := w 4; let f := w 5
    let g := baseline w
    g 12*g 20 - g 11*g 19 = (a*c)*(a*e) + (b*d)*(a*e) + (b*d)*(b*f) ∧
    g 12*g 20 - g 13*g 21 = (a*c)*(a*e) + (a*c)*(b*f) + (b*d)*(b*f) := by
  simp only [baseline,bins,target_entries]
  simp (config := {decide := true}) [total,
    AddCommMonoid.add_zero,AddCommMonoid.zero_add]
  constructor <;> grind

variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

private theorem positive_active (w : Fin 6 → K) (pos : ∀ i, 0 < w i) :
    ∀ v ∈ required, baseline w v ≠ 0 := by
  intro v hv
  have pospair (i j : Fin 6) : 0 < w i*w j := OrderedRing.mul_pos (pos i) (pos j)
  have p01 := pospair 0 1
  have p02 := pospair 0 2
  have p03 := pospair 0 3
  have p04 := pospair 0 4
  have p05 := pospair 0 5
  have p12 := pospair 1 2
  have p13 := pospair 1 3
  have p14 := pospair 1 4
  have p15 := pospair 1 5
  have p23 := pospair 2 3
  have p24 := pospair 2 4
  have p25 := pospair 2 5
  have p34 := pospair 3 4
  have p35 := pospair 3 5
  have p45 := pospair 4 5
  simp only [required,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [baseline,bins,target_entries]
    simp (config := {decide := true}) [total,
      AddCommMonoid.add_zero,AddCommMonoid.zero_add]
    grind

private theorem positive_separates (w : Fin 6 → K) (pos : ∀ i, 0 < w i) :
    discriminates (baseline w) := by
  have p (i j k l : Fin 6) : 0 < (w i*w j)*(w k*w l) :=
    OrderedRing.mul_pos (OrderedRing.mul_pos (pos i) (pos j)) (OrderedRing.mul_pos (pos k) (pos l))
  have h₁ := p 0 2 0 4
  have h₂ := p 1 3 0 4
  have h₃ := p 1 3 1 5
  have h₄ := p 0 2 1 5
  obtain ⟨r₁,r₂⟩ := residuals w
  constructor <;> grind only

/-- Unknown-support recovery for every positive target, even against signed rivals. -/
theorem positive_recovery (x : Fin 6 → K) (pos : ∀ i, 0 < x i)
    (a b c d : Word) (w : Fin 6 → K) (wn : ∀ i, w i ≠ 0)
    (h₁ : 1 < a) (h₂ : a < b) (h₃ : b < c) (h₄ : c < d) (h₅ : d < 48)
    (same : ∀ v, bins a b c d w v = baseline x v) : targetOrbit a b c d := by
  apply recover_support a b c d w wn h₁ h₂ h₃ h₄ h₅
  · simpa only [same] using positive_active x pos
  · intro v hv
    rw [same]
    exact off_target x hv
  · simpa only [discriminates,same] using positive_separates x pos

end Dimer.Support48
