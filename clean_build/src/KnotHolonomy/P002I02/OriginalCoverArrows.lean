import KnotHolonomy.P002I02.OriginalCoverCoefficients
import KnotHolonomy.P002I02.OriginalUniformizerTangent

/-!
Original color-connection readouts under actual overlap and deck maps.
The target off-axis point and equality of its physical base point are
constructed from the original chart data. No tangent-arrow identity is an
assumption: the physical tangent is transported along that proved equality.

The overlap theorem also uses the separately proved actual cover-tangent
chain rule. These results concern genuine smooth physical sections; they do
not yet assert the all-tensor I02 arrow law on arbitrary compatible families.
-/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

/-- Equality transport of the SAME original native derivative. -/
theorem originalNativeAdjoint_transport (T : ASDAdjoint.Section S.bundle)
    {x y : ASDGeometry.Complement S.completion} (h : x = y)
    (v : TangentSpace (𝓡 4) x) :
    (show ASDAdjoint.Fiber S.bundle y from h ▸ S.nativeAdjoint.val T x v) =
      S.nativeAdjoint.val T y (show TangentSpace (𝓡 4) y from h ▸ v) := by
  cases h
  rfl

/-- The original overlap sends an off-axis point to an off-axis point;
the latter fact follows from its literal base agreement. -/
def originalTransitionPoint (p q : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) :
    ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts q).chart :=
  ⟨F.change z.val, by
    constructor
    · exact F.target_subset (F.change.map_source hz)
    · rw [F.base_agreement z.val hz]
      exact z.property.2⟩

theorem originalTransitionPoint_base (p q : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) :
    ASDAdjoint.coverPoint nu (S.atlas.charts q).chart
      (originalTransitionPoint S p q F z hz) =
        ASDAdjoint.coverPoint nu (S.atlas.charts p).chart z :=
  Subtype.ext (F.base_agreement z.val hz)

variable (hS : S.GeometryConditions)

/-- The coefficient derivative readout transforms by the original actual
fiber transition, evaluated at the same physical tangent vector. -/
theorem originalCoverDerivativeReadout_transition_native
    (p q : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) (v : Model 4) :
    let w := originalTransitionPoint S p q F z hz
    let hbase := originalTransitionPoint_base S p q F z hz
    F.linear z.val (originalCoverDerivativeReadout S hS p T z.val v) =
      (S.atlas.charts q).fiberIsometry w
        (S.nativeAdjoint.val T (ASDAdjoint.coverPoint nu (S.atlas.charts q).chart w)
          (hbase.symm ▸ ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z v)) := by
  dsimp only
  rw [originalCoverDerivativeReadout_eq_native S hS p T hT z v]
  have h := F.actual_transition z (originalTransitionPoint S p q F z hz)
    hz rfl (originalTransitionPoint_base S p q F z hz)
    (S.nativeAdjoint.val T (ASDAdjoint.coverPoint nu (S.atlas.charts p).chart z)
      (ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z v))
  simpa only [originalNativeAdjoint_transport] using h

/-- Actual first covariant derivative naturality on an original overlap,
including the coordinate-arrow differential. No tangent equality is assumed. -/
theorem originalCoverDerivativeReadout_transition
    (p q : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) (v : Model 4) :
    F.linear z.val (originalCoverDerivativeReadout S hS p T z.val v) =
      originalCoverDerivativeReadout S hS q T (F.change z.val)
        (fderiv ℝ F.change z.val v) := by
  have h := originalCoverDerivativeReadout_transition_native S hS p q F T hT z hz v
  have ht := originalOverlap_coverTangent S.bundle (S.atlas.charts p) (S.atlas.charts q)
    F z hz (originalTransitionPoint S p q F z hz) rfl v
  dsimp only at h ht
  rw [ht] at h
  exact h.trans (originalCoverDerivativeReadout_eq_native S hS q T hT
    (originalTransitionPoint S p q F z hz) (fderiv ℝ F.change z.val v)).symm

/-- The same original overlap readout, in the within-domain derivative
convention used by the fixed native-atlas schema. -/
theorem originalCoverDerivativeReadout_transition_within
    (p q : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) (v : Model 4) :
    F.linear z.val (originalCoverDerivativeReadout S hS p T z.val v) =
      originalCoverDerivativeReadout S hS q T (F.change z.val)
        (fderivWithin ℝ F.change F.change.source z.val v) := by
  rw [fderivWithin_of_isOpen F.change.open_source hz]
  exact originalCoverDerivativeReadout_transition S hS p q F T hT z hz v

/-- The actual deck map stays off the axis because its physical base point
is unchanged, using the original `deck_base` field. -/
def originalDeckPoint (p : Completion.Surface d) (k : ℤ)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart :=
  ⟨ASDAdjoint.deckCoordinates nu k z.val, by
    constructor
    · exact (S.atlas.charts p).deck_source k z.val z.property.1
    · rw [(S.atlas.charts p).deck_base k z.val z.property.1]
      exact z.property.2⟩

theorem originalDeckPoint_base (p : Completion.Surface d) (k : ℤ)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) :
    ASDAdjoint.coverPoint nu (S.atlas.charts p).chart (originalDeckPoint S p k z) =
      ASDAdjoint.coverPoint nu (S.atlas.charts p).chart z :=
  Subtype.ext ((S.atlas.charts p).deck_base k z.val z.property.1)

/-- The same actual derivative readout transforms by the original isotropy
character, without an independently chosen representation. -/
theorem originalCoverDerivativeReadout_deck_native
    (p : Completion.Surface d) (k : ℤ)
    (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (v : Model 4) :
    let w := originalDeckPoint S p k z
    let hbase := originalDeckPoint_base S p k z
    (S.atlas.charts p).isotropy k (originalCoverDerivativeReadout S hS p T z.val v) =
      (S.atlas.charts p).fiberIsometry w
        (S.nativeAdjoint.val T (ASDAdjoint.coverPoint nu (S.atlas.charts p).chart w)
          (hbase.symm ▸ ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z v)) := by
  dsimp only
  rw [originalCoverDerivativeReadout_eq_native S hS p T hT z v]
  have h := (S.atlas.charts p).deck_fibers k z (originalDeckPoint S p k z)
    rfl (originalDeckPoint_base S p k z)
    (S.nativeAdjoint.val T (ASDAdjoint.coverPoint nu (S.atlas.charts p).chart z)
      (ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z v))
  simpa only [originalNativeAdjoint_transport] using h.symm

/-- Actual first covariant derivative deck naturality, with the differential
of the original constant deck rotation on its tangent slot. -/
theorem originalCoverDerivativeReadout_deck
    (p : Completion.Surface d) (k : ℤ)
    (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (v : Model 4) :
    (S.atlas.charts p).isotropy k (originalCoverDerivativeReadout S hS p T z.val v) =
      originalCoverDerivativeReadout S hS p T (ASDAdjoint.deckCoordinates nu k z.val)
        (originalDeckLinearMap nu k v) := by
  have h := originalCoverDerivativeReadout_deck_native S hS p k T hT z v
  have ht := originalDeck_coverTangent S.bundle (S.atlas.charts p) k z
    (originalDeckPoint S p k z) rfl v
  dsimp only at h ht
  rw [ht] at h
  exact h.trans (originalCoverDerivativeReadout_eq_native S hS p T hT
    (originalDeckPoint S p k z) (originalDeckLinearMap nu k v)).symm

#print axioms originalNativeAdjoint_transport
#print axioms originalTransitionPoint
#print axioms originalTransitionPoint_base
#print axioms originalCoverDerivativeReadout_transition_native
#print axioms originalCoverDerivativeReadout_transition
#print axioms originalCoverDerivativeReadout_transition_within
#print axioms originalDeckPoint
#print axioms originalDeckPoint_base
#print axioms originalCoverDerivativeReadout_deck_native
#print axioms originalCoverDerivativeReadout_deck

end KnotHolonomy.P002I02
