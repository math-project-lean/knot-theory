import KnotHolonomy.FullContracts20261013.ASDSetup

/-!
P002 / C0306-048: the original reference-connection coefficient on each
original full singular cover. The witness is selected from the supplied
GeometryConditions for the very same Raw object. No independent connection,
smoothness hypothesis, metric, density, or arrow law is an input.

This module does not claim the remaining NativeAtlasData adapter, tangent
Christoffel compatibility, all-arrow naturality, or measure finiteness.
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
variable (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- The full-cover coefficient of this exact original analytic reference.
Its smooth extension is already supplied by `hS.coverConnection`, and its
agreement is with `S.nativeAdjoint` for `S.reference.val.val`. -/
def originalCoverCoefficient (p : Completion.Surface d) :
    Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel :=
  Classical.choose (hS.coverConnection p)

theorem originalCoverCoefficient_condition (p : Completion.Surface d) :
    ASDAdjoint.CoverConnectionCondition S.bundle (S.atlas.charts p) S.adjoint
      S.reference.val.val S.nativeAdjoint (originalCoverCoefficient S hS p) :=
  Classical.choose_spec (hS.coverConnection p)

/-- Smoothness holds on the original FULL uniformizer, including its axis. -/
theorem originalCoverCoefficient_smooth (p : Completion.Surface d) :
    ContDiffOn ℝ ∞ (originalCoverCoefficient S hS p)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart) :=
  (originalCoverCoefficient_condition S hS p).1

/-- Skewness is for the original adjoint-model inner product. -/
theorem originalCoverCoefficient_skew (p : Completion.Surface d)
    (z : Model 4)
    (hz : z ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (v : Model 4) (a b : ASDAdjoint.AdjointModel) :
    inner ℝ (originalCoverCoefficient S hS p z v a) b +
      inner ℝ a (originalCoverCoefficient S hS p z v b) = 0 :=
  (originalCoverCoefficient_condition S hS p).2.1 z hz v a b

/-- The local first derivative read from the original physical adjoint
connection, in the SAME chosen original cover frame. -/
def originalCoverDerivativeReadout (p : Completion.Surface d)
    (T : ASDAdjoint.Section S.bundle) (z : Model 4) (v : Model 4) :
    ASDAdjoint.AdjointModel :=
  fderivWithin ℝ (ASDAdjoint.localLift S.bundle (S.atlas.charts p) T)
      (ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart) z v +
    originalCoverCoefficient S hS p z v
      (ASDAdjoint.localLift S.bundle (S.atlas.charts p) T z)

theorem originalCoverDerivativeReadout_eq_native
    (p : Completion.Surface d) (T : ASDAdjoint.Section S.bundle)
    (hT : ASDAdjoint.SmoothSection S.bundle S.adjoint T)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (v : Model 4) :
    originalCoverDerivativeReadout S hS p T z.val v =
      (S.atlas.charts p).fiberIsometry z
        (S.nativeAdjoint.val T (ASDAdjoint.coverPoint nu (S.atlas.charts p).chart z)
          (ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z v)) :=
  (originalCoverCoefficient_condition S hS p).2.2 T hT z v

/-- Changing only the proof of the same geometric conditions does not change
the chosen original coefficient. This is proof irrelevance, not a change of
reference connection or a uniqueness assertion for arbitrary local data. -/
theorem originalCoverCoefficient_proof_irrel
    (hS' : S.GeometryConditions) (p : Completion.Surface d) :
    originalCoverCoefficient S hS p = originalCoverCoefficient S hS' p := rfl

#print axioms originalCoverCoefficient
#print axioms originalCoverCoefficient_condition
#print axioms originalCoverCoefficient_smooth
#print axioms originalCoverCoefficient_skew
#print axioms originalCoverDerivativeReadout
#print axioms originalCoverDerivativeReadout_eq_native
#print axioms originalCoverCoefficient_proof_irrel

end KnotHolonomy.P002I02
