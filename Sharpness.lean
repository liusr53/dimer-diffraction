import Dimer

namespace Dimer
variable {I : Type}

/-- A mask distinguishes every pair except the explicitly classified ambiguities. -/
def Sufficient (S E : I → I → Prop) : Prop :=
  ∀ x y : Signal I Rat, Nonzero x →
    (∀ i j, S i j → side x i j = side y i j) →
    (∀ i j, E i j → middle x i j = middle y i j) → Compatible x y

private def original (u : I → Rat) : Signal I Rat := ⟨fun _ => 1, fun i => 2*u i⟩
private def rival (u : I → Rat) : Signal I Rat := ⟨fun _ => 2, u⟩

private theorem witness_side (u : I → Rat) (i j : I) :
    side (original u) i j = side (rival u) i j := by
  simp [side, original, rival]

private theorem witness_middle {u : I → Rat} {i j : I} (p : u i*u j = 1) :
    middle (original u) i j = middle (rival u) i j := by
  simp only [middle, original, rival]
  grind

private theorem witness_sign {u : I → Rat} (o : I) (h : Compatible (original u) (rival u)) :
    ∃ e : Rat, e*e = 1 ∧ ∀ i, u i = e := by
  rcases h with ⟨e,he,g⟩ | ⟨_,e,he,g⟩
  · have k := (g o).1
    simp [rival, original] at k
    grind
  · exact ⟨e,he,fun i => by simpa [original, rival] using (g i).2.2⟩

theorem necessary_connected (S E : I → I → Prop) (o : I) (h : Sufficient S E) :
    Connected E o := by
  classical
  intro P invariant atRoot
  let u := fun i => if P i then (1 : Rat) else -1
  have nz : Nonzero (original u) := by
    intro i
    by_cases hi : P i <;> simp [original,u,hi] <;> grind
  have mid (i j) (e : E i j) : middle (original u) i j = middle (rival u) i j := by
    apply witness_middle
    have k := invariant i j e
    by_cases hi : P i
    · simp [u,hi,k.mp hi]
    · have hj : ¬ P j := fun v => hi (k.mpr v)
      simp [u,hi,hj] <;> grind
  obtain ⟨v,_,fixed⟩ := witness_sign o (h _ _ nz (fun i j _ => witness_side u i j) mid)
  have rootVal := fixed o
  simp [u,atRoot] at rootVal
  intro i
  apply Classical.byContradiction
  intro hi
  have z := fixed i
  simp [u,hi] at z
  grind

theorem necessary_odd (S E : I → I → Prop) (o : I) (h : Sufficient S E) : Odd E := by
  classical
  intro ⟨P,flip⟩
  let u := fun i => if P i then (3 : Rat) else 1/3
  have nz : Nonzero (original u) := by
    intro i
    by_cases hi : P i <;> simp [original,u,hi] <;> grind
  have mid (i j) (e : E i j) : middle (original u) i j = middle (rival u) i j := by
    apply witness_middle
    have k := flip i j e
    by_cases hi : P i
    · simp [u,hi,k.mp hi] <;> grind
    · have hj : P j := by grind only
      simp [u,hi,hj] <;> grind
  obtain ⟨v,hv,fixed⟩ := witness_sign o (h _ _ nz (fun i j _ => witness_side u i j) mid)
  rw [← fixed o] at hv
  by_cases ho : P o <;> simp [u,ho] at hv <;> revert hv <;> grind

/-- The converse needs no connectivity at all on the side mask. Rational witnesses suffice. -/
theorem mask_iff (S E : I → I → Prop) (o : I) (hs : SideConnected S o)
    (inc : ∀ i, (∃ j, S i j) ∧ (∃ j, S j i)) :
    Sufficient S E ↔ Connected E o ∧ Odd E := by
  constructor
  · intro h
    exact ⟨necessary_connected S E o h, necessary_odd S E o h⟩
  · rintro ⟨hc,ho⟩ x y hx hside hmid
    exact classify x y hx S E o hs inc hc ho hside hmid

end Dimer
