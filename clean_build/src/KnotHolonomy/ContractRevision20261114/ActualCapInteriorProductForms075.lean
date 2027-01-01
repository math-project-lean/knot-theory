import KnotHolonomy.ContractRevision20261109.SourceActualCapInteriorModel
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler0.

NEWOWN all-degree PRODUCT-coefficient forms on the literal SAME filled
cap interior. Its existing Euclidean chart structure AND IsManifold infinity
are installed from the original producer. Neither is a SOURCE hypothesis.
The coefficient space is the unchanged real AdjointModel; the product
bundle is not identified with an ordinary bundle on the coarse branch axis.

Smoothness below is the explicit normed CAM-valued chart criterion, not an
opaque certificate: actual inverse-chart mfderiv acts in EVERY tangent slot.
The local exterior receiver uses stock unscaled extDerivWithin on the actual
open chart target, so behavior of totalized inverse charts outside that
target is not used. This file deliberately does NOT assert gluing of these
local derivatives, a native D3/D4, a smooth deck action, an original-fiber
identification, a collar coverage theorem, or a physical measure result.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorModel

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The existing open subtype, INCLUDING all its original interior axis points. -/
abbrev ActualCapInterior := capInteriorOpen x d n hn

/-- The coefficient family of the NEWOWN upstairs product bundle. -/
abbrev CapProductFiber (_p : ActualCapInterior x d n hn) := AdjointModel

/-- Its total space has the literal product topology/smooth product model. -/
abbrev CapProductTotal := ActualCapInterior x d n hn × AdjointModel

/-- All-degree tangent-alternating forms with values in that product fibre.
This is not a retag of the complement-only associated bundle. -/
def CapProductRawForm (k : ℕ) : Type :=
  letI := capInteriorEuclideanChartedSpace x d n hn
  (p : ActualCapInterior x d n hn) →
    TangentSpace 𝓘(ℝ,E4) p [⋀^Fin k]→L[ℝ] CapProductFiber x d n hn p

/-- Exact all-slot coordinate representative in an ACTUAL cap chart. -/
def capProductCoordinateForm (k : ℕ) (α : CapProductRawForm x d n hn k)
    (p : ActualCapInterior x d n hn) (z : E4) : E4 [⋀^Fin k]→L[ℝ] AdjointModel := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let c := chartAt E4 p
  exact (α (c.symm z)).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)

/-- Explicit chart smoothness of a TEST FORM, not a new Raw/SOURCE premise.
Only actual open chart targets occur. -/
def CapProductFormSmooth (k : ℕ) (α : CapProductRawForm x d n hn k) : Prop :=
  letI := capInteriorEuclideanChartedSpace x d n hn
  ∀ p : ActualCapInterior x d n hn,
    ContDiffOn ℝ ∞ (capProductCoordinateForm x d n hn k α p) (chartAt E4 p).target

/-- Bundled genuine smooth product-coefficient forms in every degree. -/
abbrev CapProductSmoothForm (k : ℕ) :=
  {α : CapProductRawForm x d n hn k // CapProductFormSmooth x d n hn k α}

/-- Forget alternation on the SAME product fibre and the SAME tangent slots. -/
def capProductUnderlyingTensor (k : ℕ) (α : CapProductRawForm x d n hn k) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    (p : ActualCapInterior x d n hn) →
      ContinuousMultilinearMap ℝ (fun _ : Fin k => TangentSpace 𝓘(ℝ,E4) p)
        (CapProductFiber x d n hn p) :=
  fun p => (α p).toContinuousMultilinearMap

/-- Candidate LOCAL derivative. Global chart independence/gluing is a
subsequent proof, not a hidden field of this definition. -/
def capProductChartExterior (k : ℕ) (α : CapProductRawForm x d n hn k)
    (p : ActualCapInterior x d n hn) (z : E4) :
    E4 [⋀^Fin (k + 1)]→L[ℝ] AdjointModel := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  exact extDerivWithin (capProductCoordinateForm x d n hn k α p)
    (chartAt E4 p).target z

/-- Actual coordinate readback retains mfderiv in EACH of the k slots. -/
theorem capProductCoordinateForm_apply (k : ℕ) (α : CapProductRawForm x d n hn k)
    (p : ActualCapInterior x d n hn) (z : E4) (v : Fin k → E4) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    capProductCoordinateForm x d n hn k α p z v =
      α ((chartAt E4 p).symm z) (fun i =>
        mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (chartAt E4 p).symm z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v i))) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  rfl

/-- Genuine all-degree LOCAL exterior sum, with no factorial. Smoothness
and unique differentiation are DERIVED from the test form and actual open
chart target; neither is added as an original SOURCE assumption. -/
theorem capProductChartExterior_apply (k : ℕ) (α : CapProductRawForm x d n hn k)
    (hα : CapProductFormSmooth x d n hn k α)
    (p : ActualCapInterior x d n hn) (z : E4)
    (hz : letI := capInteriorEuclideanChartedSpace x d n hn
      z ∈ (chartAt E4 p).target) (v : Fin (k + 1) → E4) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    capProductChartExterior x d n hn k α p z v =
      ∑ i, (-1) ^ i.val • fderivWithin ℝ
        (fun y => capProductCoordinateForm x d n hn k α p y (i.removeNth v))
        (chartAt E4 p).target z (v i) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have hd : DifferentiableWithinAt ℝ
      (capProductCoordinateForm x d n hn k α p) (chartAt E4 p).target z :=
    (hα p z hz).differentiableWithinAt (by simp)
  exact extDerivWithin_apply hd ((chartAt E4 p).open_target.uniqueDiffOn z hz) v

end KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075
