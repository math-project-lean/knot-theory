import KnotHolonomy.Dots.Development.BoundaryTransport.Descent

/-!
# Periodic gauge descent and holonomy conjugacy

Gauge maps here are actual SU(2)-valued functions with an explicit periodicity
hypothesis. This file proves their set-level descent and transport identities.
It does not assert differentiability, connection transformation by derivatives,
existence of a gauge satisfying a normal form, or exterior gauge equivalence.
-/
noncomputable section
namespace KnotHolonomy.Dots.Development.BoundaryTransport

open KnotHolonomy.Analysis.SU2BoundaryPlane

/-- Actual periodic maps; periodicity is an explicit hypothesis, not a desired
analytic conclusion packaged as a field. -/
def PeriodicGauge := {g : Plane → SU2 // ∀ p k, g (p + deckEmbedding k) = g p}

/-- A periodic map genuinely factors through the lattice quotient. -/
def gaugeOnBase (g : PeriodicGauge) : PeriodicBase → SU2 := Quotient.lift g.val
  (by
    rintro p q ⟨k, rfl⟩
    exact (g.property p k).symm)

@[simp] theorem gaugeOnBase_project (g : PeriodicGauge) (p : Plane) :
    gaugeOnBase g (project p) = g.val p := rfl

/-- Gauge action on the product total space, by left multiplication. -/
def gaugeOnTotal (g : PeriodicGauge) (e : PeriodicTotal) : PeriodicTotal :=
  (e.1, gaugeOnBase g e.1 * e.2)

@[simp] theorem gaugeOnTotal_base (g : PeriodicGauge) (e : PeriodicTotal) :
    (gaugeOnTotal g e).1 = e.1 := rfl

/-- The descended gauge action preserves the principal right action. -/
theorem gaugeOnTotal_right (g : PeriodicGauge) (e : PeriodicTotal) (h : SU2) :
    gaugeOnTotal g (fiberRight e h) = fiberRight (gaugeOnTotal g e) h := by
  simp [gaugeOnTotal, fiberRight, mul_assoc]

/-- Change of trivialization for descended transport; both endpoint gauges
are evaluated on quotient classes, so the definition is representative-free. -/
def gaugedTransport (ω v : ℝ) (g : PeriodicGauge) (a : TransportArrow) : SU2 :=
  gaugeOnBase g (target a) * descendedTransport ω v a * (gaugeOnBase g (source a))⁻¹

@[simp] theorem gaugedTransport_liftedArrow (ω v : ℝ) (g : PeriodicGauge) (p q : Plane) :
    gaugedTransport ω v g (liftedArrow p q) =
      g.val q * normalizedTransport ω v p q * (g.val p)⁻¹ := rfl

/-- The left-transport action is equivariant for the actual endpoint gauges. -/
theorem transport_gauge_equivariance (ω v : ℝ) (g : PeriodicGauge)
    (a : TransportArrow) (u : SU2) :
    gaugedTransport ω v g a * (gaugeOnBase g (source a) * u) =
      gaugeOnBase g (target a) * carry ω v a u := by
  simp [gaugedTransport, carry, mul_assoc]

@[simp] theorem gaugedTransport_identity (ω v : ℝ) (g : PeriodicGauge) (p : Plane) :
    gaugedTransport ω v g (liftedArrow p p) = 1 := by simp

/-- Cancellation of the intermediate gauge preserves chronological composition. -/
theorem gaugedTransport_comp (ω v : ℝ) (g : PeriodicGauge) (p q r : Plane) :
    gaugedTransport ω v g (liftedArrow q r) * gaugedTransport ω v g (liftedArrow p q) =
      gaugedTransport ω v g (liftedArrow p r) := by
  simp only [gaugedTransport_liftedArrow]
  rw [← normalizedTransport_comp ω v p q r]
  simp [mul_assoc]

/-- Every loop arrow has conjugate holonomy after the descended gauge change. -/
theorem gaugedTransport_loop (ω v : ℝ) (g : PeriodicGauge) (a : TransportArrow)
    (ha : target a = source a) :
    gaugedTransport ω v g a = gaugeOnBase g (source a) *
      descendedTransport ω v a * (gaugeOnBase g (source a))⁻¹ := by
  simp only [gaugedTransport, ha]

/-- In particular, lattice-loop holonomy is conjugate to the already constructed
integer deck representation, with no assumed exterior correspondence. -/
theorem gaugedTransport_deck_loop (ω v : ℝ) (g : PeriodicGauge) (p : Plane) (k : ℤ × ℤ) :
    gaugedTransport ω v g (liftedArrow p (p + deckEmbedding k)) =
      g.val p * deckHolonomy ω v (Multiplicative.ofAdd k) * (g.val p)⁻¹ := by
  rw [gaugedTransport_loop ω v g _ (deckArrow_is_loop p k), descendedTransport_deck_loop]
  rfl

end KnotHolonomy.Dots.Development.BoundaryTransport
