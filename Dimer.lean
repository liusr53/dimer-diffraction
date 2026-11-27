import Std

/-! Exact autocorrelation identifiability for arrays of real-amplitude dimers.
The algebraic direction works over any commutative field. -/
namespace Dimer
open Lean.Grind
variable {I K : Type} [Field K]

/-- Edge-invariant vertex predicates propagate from the root. Edges may be oriented. -/
def Connected (E : I → I → Prop) (root : I) : Prop :=
  ∀ P : I → Prop, (∀ i j, E i j → (P i ↔ P j)) → P root → ∀ i, P i

/-- No two-colouring flips on every measured central edge. -/
def Odd (E : I → I → Prop) : Prop :=
  ¬ ∃ P : I → Prop, ∀ i j, E i j → (P i ↔ ¬ P j)

/-- The bipartite side-product graph spans the left and right copies of the index set. -/
def SideConnected (S : I → I → Prop) (root : I) : Prop :=
  ∀ P Q : I → Prop, (∀ i j, S i j → (P i ↔ Q j)) →
    P root → ∀ i, P i ∧ Q i

structure Signal (I K : Type) where
  left : I → K
  right : I → K

def Nonzero (x : Signal I K) := ∀ i, x.left i ≠ 0 ∧ x.right i ≠ 0
def side (x : Signal I K) (i j : I) := x.left i * x.right j
def middle (x : Signal I K) (i j : I) := x.left i * x.left j + x.right i * x.right j

/-- Multiplication by a common sign or a signed swap shared by proportional dimers. -/
def Compatible (x y : Signal I K) : Prop :=
  (∃ e : K, e * e = 1 ∧ ∀ i, y.left i = e * x.left i ∧ y.right i = e * x.right i) ∨
  (∃ r e : K, e * e = 1 ∧ ∀ i, x.right i = r * x.left i ∧
    y.left i = e * x.right i ∧ y.right i = e * x.left i)

private theorem nzprod {v w : K} (hv : v ≠ 0) (hw : w ≠ 0) : v * w ≠ 0 :=
  fun h => (Field.of_mul_eq_zero h).elim hv hw

private theorem div_spec {v w : K} (h : w ≠ 0) : (v / w) * w = v := by
  rw [Field.div_eq_mul_inv]
  have := Field.inv_mul_cancel h
  grind

private theorem cancel {x y w : K} (h : w ≠ 0) (he : x*w = y*w) : x = y := by
  have hz : (x-y)*w = 0 := by grind
  rcases Field.of_mul_eq_zero hz with hx | hw
  · grind
  · exact (h hw).elim

/-- A connected set of nonzero side products fixes one reciprocal scale. -/
theorem side_gauge (x y : Signal I K) (hx : Nonzero x) (S : I → I → Prop)
    (o : I) (hs : SideConnected S o) (agree : ∀ i j, S i j → side x i j = side y i j)
    (incident : ∀ i, (∃ j, S i j) ∧ (∃ j, S j i)) :
    ∃ s : K, s ≠ 0 ∧ ∀ i, y.left i = s * x.left i ∧ x.right i = s * y.right i := by
  have yn : Nonzero y := by
    intro i
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := incident i
    have h₁ := agree i j hj
    have h₂ := agree k i hk
    have n₁ := nzprod (hx i).1 (hx j).2
    have n₂ := nzprod (hx k).1 (hx i).2
    unfold side at h₁ h₂
    constructor <;> intro z <;> grind
  let s := y.left o / x.left o
  have hroot : s * x.left o = y.left o := div_spec (hx o).1
  have sn : s ≠ 0 := by
    have := (yn o).1
    intro h
    grind
  refine ⟨s, sn, hs (fun i => y.left i = s * x.left i)
    (fun j => x.right j = s * y.right j) ?_ hroot.symm⟩
  intro i j edge
  have eqn := agree i j edge
  unfold side at eqn
  constructor
  · intro h
    apply cancel (hx i).1
    grind
  · intro h
    apply cancel (yn j).2
    grind

/-- Edge products one propagate reciprocals. An odd cycle forces one common sign. -/
theorem odd_rigidity (E : I → I → Prop) (o : I) (hc : Connected E o) (ho : Odd E)
    (u : I → K) (he : ∀ i j, E i j → u i * u j = 1) :
    ∃ e : K, e*e = 1 ∧ ∀ i, u i = e := by
  let t := u o
  have rel (i j) (h : E i j) : u i = (u j)⁻¹ := Field.eq_inv_of_mul_eq_one (he i j h)
  have orbit : ∀ i, u i = t ∨ u i = t⁻¹ := by
    apply hc (fun i => u i = t ∨ u i = t⁻¹) _ (Or.inl rfl)
    intro i j h
    rw [rel i j h]
    have h₁ := Field.inv_eq_iff_eq_iff (u j) t
    have h₂ := Field.inv_eq_iff_eq_iff (u j) (t⁻¹)
    rw [Field.inv_inv] at h₂
    grind only
  have fixed : t = t⁻¹ := by
    apply Classical.byContradiction
    intro h
    apply ho
    refine ⟨fun i => u i = t, ?_⟩
    intro i j edge
    have hi := orbit i
    have hj := orbit j
    have hij := rel i j edge
    have := Field.inv_inv t
    grind only
  have allEq (i) : u i = t := by rcases orbit i with h | h <;> grind only
  have hasEdge : ∃ i j, E i j := by
    apply Classical.byContradiction
    intro h
    exact ho ⟨fun _ => True, by intro i j hij; exact (h ⟨i,j,hij⟩).elim⟩
  obtain ⟨i,j,hij⟩ := hasEdge
  exact ⟨t, by simpa only [allEq] using he i j hij, allEq⟩

/-- The change of central coefficient in the reciprocal-scale parametrisation. -/
theorem middle_factor (a b u v s : K) :
    (s*a)*(s*b) + (u*a)*(v*b) - (a*b + (s*(u*a))*(s*(v*b))) =
      (s*s-1)*(1-u*v)*(a*b) := by grind

/-- Classification from a connected side mask and a connected non-bipartite central mask. -/
theorem classify (x y : Signal I K) (hx : Nonzero x) (S E : I → I → Prop)
    (o : I) (hs : SideConnected S o) (inc : ∀ i, (∃ j, S i j) ∧ (∃ j, S j i))
    (hc : Connected E o) (ho : Odd E)
    (hsame : ∀ i j, S i j → side x i j = side y i j)
    (hmid : ∀ i j, E i j → middle x i j = middle y i j) : Compatible x y := by
  obtain ⟨s, sn, g⟩ := side_gauge x y hx S o hs hsame inc
  by_cases ss : s*s = 1
  · left
    refine ⟨s, ss, ?_⟩
    intro i
    obtain ⟨h,k⟩ := g i
    exact ⟨h, by grind⟩
  · let u := fun i => y.right i / x.left i
    have norm (i) : u i * x.left i = y.right i := div_spec (hx i).1
    have edgeProd (i j) (edge : E i j) : u i * u j = 1 := by
      have h := hmid i j edge
      unfold middle at h
      obtain ⟨hi,ki⟩ := g i
      obtain ⟨hj,kj⟩ := g j
      rw [hi,hj,ki,kj,← norm i,← norm j] at h
      have f := middle_factor (x.left i) (x.left j) (u i) (u j) s
      have z : ((s*s-1)*(1-u i*u j))*(x.left i*x.left j) = 0 := by grind
      rcases Field.of_mul_eq_zero z with c | c
      · rcases Field.of_mul_eq_zero c with c | c <;> grind
      · exact (nzprod (hx i).1 (hx j).1 c).elim
    obtain ⟨e,ee,constant⟩ := odd_rigidity E o hc ho u edgeProd
    right
    refine ⟨s*e,e,ee,?_⟩
    intro i
    obtain ⟨hi,ki⟩ := g i
    have n := norm i
    rw [constant] at n
    exact ⟨by grind, by grind, n.symm⟩

/-- Either listed alternative preserves all inter-dimer lags, including unmeasured ones. -/
theorem compatible_data {x y : Signal I K} (h : Compatible x y) (i j : I) :
    side x i j = side y i j ∧ middle x i j = middle y i j := by
  unfold side middle
  rcases h with ⟨e,ee,g⟩ | ⟨r,e,ee,g⟩
  · obtain ⟨hi,ki⟩ := g i
    obtain ⟨hj,kj⟩ := g j
    constructor <;> grind
  · obtain ⟨pi,hi,ki⟩ := g i
    obtain ⟨pj,hj,kj⟩ := g j
    constructor <;> grind

/-- A nonzero two-by-two minor removes the proportional-dimer ambiguity. -/
theorem unique_of_minor {x y : Signal I K} (h : Compatible x y) (i j : I)
    (minor : x.left i * x.right j ≠ x.left j * x.right i) :
    (∀ k, y.left k = x.left k ∧ y.right k = x.right k) ∨
    (∀ k, y.left k = -x.left k ∧ y.right k = -x.right k) := by
  rcases h with ⟨e,ee,g⟩ | ⟨r,e,ee,g⟩
  · have z : (e-1)*(e+1) = 0 := by grind
    rcases Field.of_mul_eq_zero z with ep | em
    · left; intro k; obtain ⟨a,b⟩ := g k; constructor <;> grind
    · right; intro k; obtain ⟨a,b⟩ := g k; constructor <;> grind
  · have hi := (g i).1
    have hj := (g j).1
    exfalso; apply minor; grind

end Dimer
