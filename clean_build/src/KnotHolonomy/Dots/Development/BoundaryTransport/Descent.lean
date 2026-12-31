import KnotHolonomy.Analysis.SU2BoundaryPlane

/-!
# Lattice descent of the constructed periodic-plane transport

This internal boundary-local construction uses the actual `deckEmbedding` and
actual special-unitary `normalizedTransport` from the frozen analytic source.
The base is a set quotient of the plane by its 2π integer lattice. Arrows are
lifted endpoint pairs modulo *simultaneous* deck translation. Keeping the arrow,
rather than just its projected endpoints, retains winding and loop holonomy.

No identification with the fixed `KnotBoundaryTorus.TorusSource` is asserted.
No quotient topology, smooth bundle atlas, path-lifting theorem, preferred
longitude, or exterior flat-connection correspondence is supplied here.
-/
noncomputable section

namespace KnotHolonomy.Dots.Development.BoundaryTransport

open KnotHolonomy.Analysis.SU2BoundaryPlane

/-- Orbit equivalence for translations by an explicitly supplied lattice map. -/
def translationSetoid {V : Type*} [AddCommGroup V] (D : (ℤ × ℤ) →+ V) : Setoid V where
  r x y := ∃ k, y = x + D k
  iseqv := {
    refl := fun x => ⟨0, by simp⟩
    symm := by
      rintro x y ⟨k, rfl⟩
      exact ⟨-k, by simp⟩
    trans := by
      rintro x y z ⟨k, rfl⟩ ⟨l, rfl⟩
      exact ⟨k + l, by simp [map_add, add_assoc]⟩ }

/-- Internal lattice quotient, not a replacement for the common actual torus. -/
def PeriodicBase := Quotient (translationSetoid deckEmbedding)

/-- Projection of actual plane points to their lattice classes. -/
def project (p : Plane) : PeriodicBase := Quotient.mk _ p

@[simp] theorem project_deck (p : Plane) (k : ℤ × ℤ) :
    project (p + deckEmbedding k) = project p :=
  (Quotient.sound (show (translationSetoid deckEmbedding).r p
    (p + deckEmbedding k) from ⟨k, rfl⟩)).symm

/-- Simultaneous deck translation of both endpoints. -/
def diagonalDeckEmbedding : (ℤ × ℤ) →+ (Plane × Plane) :=
  deckEmbedding.prod deckEmbedding

/-- Lifted endpoint pairs modulo one simultaneous deck translation.
Independent translation of the two endpoints would erase loop holonomy. -/
def TransportArrow := Quotient (translationSetoid diagonalDeckEmbedding)

/-- The arrow represented by one pair of actual plane endpoints. -/
def liftedArrow (p q : Plane) : TransportArrow := Quotient.mk _ (p, q)

@[simp] theorem liftedArrow_deck (p q : Plane) (k : ℤ × ℤ) :
    liftedArrow (p + deckEmbedding k) (q + deckEmbedding k) = liftedArrow p q :=
  (Quotient.sound (show (translationSetoid diagonalDeckEmbedding).r (p, q)
    (p + deckEmbedding k, q + deckEmbedding k) from ⟨k, rfl⟩)).symm

/-- Source of the quotient arrow. -/
def source : TransportArrow → PeriodicBase := Quotient.lift
  (fun a : Plane × Plane => project a.1)
  (by
    rintro a b ⟨k, rfl⟩
    exact (project_deck a.1 k).symm)

/-- Target of the quotient arrow. -/
def target : TransportArrow → PeriodicBase := Quotient.lift
  (fun a : Plane × Plane => project a.2)
  (by
    rintro a b ⟨k, rfl⟩
    exact (project_deck a.2 k).symm)

@[simp] theorem source_liftedArrow (p q : Plane) : source (liftedArrow p q) = project p := rfl
@[simp] theorem target_liftedArrow (p q : Plane) : target (liftedArrow p q) = project q := rfl

/-- Translation invariance proved from the actual displacement formula. -/
theorem normalizedTransport_translate (ω v : ℝ) (p q d : Plane) :
    normalizedTransport ω v (p + d) (q + d) = normalizedTransport ω v p q := by
  unfold normalizedTransport
  congr 1
  abel

/-- Composition of the actual SU(2) solutions, in chronological order. -/
theorem normalizedTransport_comp (ω v : ℝ) (p q r : Plane) :
    normalizedTransport ω v q r * normalizedTransport ω v p q =
      normalizedTransport ω v p r := by
  simp only [normalizedTransport_endpoint]
  simp [mul_assoc]

/-- SU(2) transport descends to the simultaneous-deck quotient, not merely to
an unordered pair or to a pair of projected points. -/
def descendedTransport (ω v : ℝ) : TransportArrow → SU2 := Quotient.lift
  (fun a : Plane × Plane => normalizedTransport ω v a.1 a.2)
  (by
    rintro a b ⟨k, rfl⟩
    exact (normalizedTransport_translate ω v a.1 a.2 (deckEmbedding k)).symm)

@[simp] theorem descendedTransport_liftedArrow (ω v : ℝ) (p q : Plane) :
    descendedTransport ω v (liftedArrow p q) = normalizedTransport ω v p q := rfl

@[simp] theorem descendedTransport_identity (ω v : ℝ) (p : Plane) :
    descendedTransport ω v (liftedArrow p p) = 1 := by simp

/-- Composition for matching lifted endpoints; no general quotient-groupoid
composition or topological path-groupoid identification is assumed. -/
theorem descendedTransport_comp (ω v : ℝ) (p q r : Plane) :
    descendedTransport ω v (liftedArrow q r) *
      descendedTransport ω v (liftedArrow p q) =
      descendedTransport ω v (liftedArrow p r) :=
  normalizedTransport_comp ω v p q r

/-- The explicit product total space over the lattice quotient. -/
abbrev PeriodicTotal := PeriodicBase × SU2

/-- The canonical right SU(2) fiber action on this product total space. -/
def fiberRight (e : PeriodicTotal) (h : SU2) : PeriodicTotal := (e.1, e.2 * h)

@[simp] theorem fiberRight_base (e : PeriodicTotal) (h : SU2) :
    (fiberRight e h).1 = e.1 := rfl

@[simp] theorem fiberRight_one (e : PeriodicTotal) : fiberRight e 1 = e := by
  cases e
  simp [fiberRight]

theorem fiberRight_mul (e : PeriodicTotal) (h j : SU2) :
    fiberRight (fiberRight e h) j = fiberRight e (h * j) := by
  simp [fiberRight, mul_assoc]

/-- The product-fiber right action is free. -/
theorem fiberRight_free (e : PeriodicTotal) (h j : SU2)
    (he : fiberRight e h = fiberRight e j) : h = j := by
  exact mul_left_cancel (congrArg Prod.snd he)

/-- The right action is transitive on each actual product fiber. -/
theorem fiberRight_transitive (e f : PeriodicTotal) (he : e.1 = f.1) :
    ∃ h : SU2, fiberRight e h = f := by
  refine ⟨e.2⁻¹ * f.2, ?_⟩
  apply Prod.ext
  · exact he
  · simp [fiberRight]

/-- Transport in the canonical fiber coordinate, acting by left multiplication. -/
def carry (ω v : ℝ) (a : TransportArrow) (u : SU2) : SU2 :=
  descendedTransport ω v a * u

/-- A total-space endpoint is constructed in the target fiber. The input `u`
is the canonical coordinate of a point in the source fiber. -/
def transportedPoint (ω v : ℝ) (a : TransportArrow) (u : SU2) : PeriodicTotal :=
  (target a, carry ω v a u)

@[simp] theorem transportedPoint_base (ω v : ℝ) (a : TransportArrow) (u : SU2) :
    (transportedPoint ω v a u).1 = target a := rfl

/-- Transport intertwines the principal right action. -/
theorem transportedPoint_right (ω v : ℝ) (a : TransportArrow) (u h : SU2) :
    transportedPoint ω v a (u * h) = fiberRight (transportedPoint ω v a u) h := by
  simp [transportedPoint, carry, fiberRight, mul_assoc]

theorem carry_comp (ω v : ℝ) (p q r : Plane) (u : SU2) :
    carry ω v (liftedArrow q r) (carry ω v (liftedArrow p q) u) =
      carry ω v (liftedArrow p r) u := by
  unfold carry
  rw [← mul_assoc, descendedTransport_comp]

/-- A lifted endpoint displaced by the lattice projects to a loop. -/
theorem deckArrow_is_loop (p : Plane) (k : ℤ × ℤ) :
    target (liftedArrow p (p + deckEmbedding k)) =
      source (liftedArrow p (p + deckEmbedding k)) := by simp

/-- Holonomy of this actual quotient arrow is the frozen integer representation. -/
theorem descendedTransport_deck_loop (ω v : ℝ) (p : Plane) (k : ℤ × ℤ) :
    descendedTransport ω v (liftedArrow p (p + deckEmbedding k)) =
      deckHolonomy ω v (Multiplicative.ofAdd k) := by
  change planeTransport ω v ((p + deckEmbedding k) - p) = _
  have h : (p + deckEmbedding k) - p = deckEmbedding k := by abel
  rw [h]
  rfl

/-- Endpoint arrow of a supplied real plane path. No unproved lifting existence
for paths in the quotient is built into this definition. -/
def pathArrow (γ : ℝ → Plane) (s t : ℝ) : TransportArrow := liftedArrow (γ s) (γ t)

/-- Simultaneously shifting an entire lifted path gives the same arrow. -/
theorem pathArrow_deck (γ : ℝ → Plane) (s t : ℝ) (k : ℤ × ℤ) :
    pathArrow (fun r => γ r + deckEmbedding k) s t = pathArrow γ s t :=
  liftedArrow_deck (γ s) (γ t) k

/-- The descended path transport is the explicit analytic solution: along
any differentiable lifted real path it obeys the frozen matrix ODE. -/
theorem descendedTransport_path_parallel_equation (ω v : ℝ) (γ : ℝ → Plane)
    (hγ : Differentiable ℝ γ) (t₀ t : ℝ) :
    deriv (fun s : ℝ =>
      (descendedTransport ω v (pathArrow γ t₀ s) :
        KnotHolonomy.Analysis.SU2AngularConnection.Matrix2)) t +
      constantConnection ω v (deriv γ t) *
        (descendedTransport ω v (pathArrow γ t₀ t) :
          KnotHolonomy.Analysis.SU2AngularConnection.Matrix2) = 0 :=
  normalizedTransport_path_parallel_equation ω v γ hγ t₀ t

end KnotHolonomy.Dots.Development.BoundaryTransport
