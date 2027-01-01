import KnotHolonomy.ContractRevision20261114.ActualCapLowerCoefficientEmbedding028
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler/guard0.

The EXACT C-valued same-cap coordinate/assembled-D formulas used in028
have every-chart readback. Faithful original lowerNative embedding +
actual Adj016 readback +027 coefficient naturality produce it; no desired
chart identity is a premise. Chart-local C-infinity then follows DIRECTLY
from the genuine C-valued normed fderiv-infinity/altCLM calculation used
in actual017, NOT by assuming a continuous lowerCoordinate inverse.
Stock unscaled local d-square-zero gives intrinsic assembled d-square-zero.

The optional scalar lowerCoordinate CLM has NOT been constructed/claimed
here and is NOT needed for this route. The original topological tangent
carrier is preserved, normed calculus occurs ONLY in E4 charts. No ambient
Adjoint complex Module, curved native-D/physical-gauge/holonomy-character/
primitive/PD/FullContract identification is supplied.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261114.ActualCapComplexGlobalD029
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075
open KnotHolonomy.ContractRevision20261114.ActualCapProductChartExteriorNaturality075
open KnotHolonomy.ContractRevision20261114.ActualCapLowerCoefficientEmbedding028
open KnotHolonomy.ContractRevision20261114.LowerRootNative057
open KnotHolonomy.ContractRevision20261114.ActualLowerCoefficientExterior027

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

private abbrev ComplexRaw (k : ℕ) : Type :=
  letI := capInteriorEuclideanChartedSpace x d n hn
  (p : ActualCapInterior x d n hn) → TangentSpace 𝓘(ℝ,E4) p [⋀^Fin k]→L[ℝ] ℂ

private def complexCoordinate (k : ℕ) (A : ComplexRaw x d n hn k)
    (p : ActualCapInterior x d n hn) (z : E4) : E4 [⋀^Fin k]→L[ℝ] ℂ := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let c := chartAt E4 p
  exact (A (c.symm z)).compContinuousLinearMap
    ((mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c.symm z).comp
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap)

private def ComplexSmooth (k : ℕ) (A : ComplexRaw x d n hn k) : Prop :=
  letI := capInteriorEuclideanChartedSpace x d n hn
  ∀ p : ActualCapInterior x d n hn,
    ContDiffOn ℝ ∞ (complexCoordinate x d n hn k A p) (chartAt E4 p).target

private def complexAssembledD (k : ℕ) (A : ComplexRaw x d n hn k) :
    ComplexRaw x d n hn (k + 1) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  exact fun p =>
    (extDerivWithin (complexCoordinate x d n hn k A p)
      (chartAt E4 p).target ((chartAt E4 p) p)).compContinuousLinearMap
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) ((chartAt E4 p) p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) (chartAt E4 p) p))

private theorem lower_coordinate (k : ℕ) (A : ComplexRaw x d n hn k)
    (p : ActualCapInterior x d n hn) :
    capProductCoordinateForm x d n hn k (capLowerRawEmbedding x d n hn k A) p =
      fun z => lowerCoefficientCAM (E := E4) k (complexCoordinate x d n hn k A p z) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  funext z
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

/-- Every ACTUAL cap chart reads the C-assembled globalD as the genuine
UNSCALED local exterior derivative. Derived by faithful lower embedding. -/
theorem complexAssembledD_coordinate (k : ℕ) (A : ComplexRaw x d n hn k)
    (hA : ComplexSmooth x d n hn k A) (p : ActualCapInterior x d n hn) (z : E4)
    (hz : letI := capInteriorEuclideanChartedSpace x d n hn
      z ∈ (chartAt E4 p).target) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    complexCoordinate x d n hn (k + 1) (complexAssembledD x d n hn k A) p z =
      extDerivWithin (complexCoordinate x d n hn k A p) (chartAt E4 p).target z := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  let U := (chartAt E4 p).target
  have hc := capLowerRawEmbedding_calculus x d n hn k A hA
  have hD : capProductGlobalD x d n hn k (capLowerRawEmbedding x d n hn k A) =
      capLowerRawEmbedding x d n hn (k + 1) (complexAssembledD x d n hn k A) := by
    funext q
    exact hc.2.1 q
  have he := capProductGlobalD_coordinateForm x d n hn k
    (capLowerRawEmbedding x d n hn k A) hc.1 p z hz
  rw [hD] at he
  change capProductCoordinateForm x d n hn (k + 1)
      (capLowerRawEmbedding x d n hn (k + 1) (complexAssembledD x d n hn k A)) p z =
    extDerivWithin (capProductCoordinateForm x d n hn k (capLowerRawEmbedding x d n hn k A) p) U z at he
  rw [lower_coordinate x d n hn (k + 1) (complexAssembledD x d n hn k A) p,
    lower_coordinate x d n hn k A p] at he
  have hlocal := (lowerCoefficientCAM_smooth_exterior (E := E4) k
    (complexCoordinate x d n hn k A p) U (chartAt E4 p).open_target.uniqueDiffOn (hA p)).2 z hz
  rw [hlocal] at he
  apply ContinuousAlternatingMap.ext
  intro v
  apply lowerNative_injective
  have hv := congrArg (fun T : E4 [⋀^Fin (k + 1)]→L[ℝ] AdjointModel => T v) he
  change lowerNative (complexCoordinate x d n hn (k + 1) (complexAssembledD x d n hn k A) p z v) =
    lowerNative (extDerivWithin (complexCoordinate x d n hn k A p) U z v) at hv
  exact hv

-- Exact opaque calculus pattern of actual017, now applied to C chart
-- coefficients. This is a NEW proof, not a scalar primitive upgrade.
private theorem fixedDerivativeOperator_contDiffOn
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (β : E4 → V) (U : Set E4) (hU : UniqueDiffOn ℝ U)
    (hβ : ContDiffOn ℝ ∞ β U) (A : (E4 →L[ℝ] V) →L[ℝ] W) :
    ContDiffOn ℝ ∞ (fun z => A (fderivWithin ℝ β U z)) U := by
  have hdf : ContDiffOn ℝ ∞ (fderivWithin ℝ β U) U :=
    ((contDiffOn_infty_iff_fderivWithin hU).1 hβ).2
  have hAGlobal : ContDiff ℝ ∞ A :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E4 →L[ℝ] V) (F := W) (n := ∞) A
  have hA : ContDiffOn ℝ ∞ A univ := hAGlobal.contDiffOn
  exact hA.comp hdf (fun _ _ => mem_univ _)

/-- C-assembled globalD preserves the ACTUAL C-valued chart smoothness
criterion and its square is zero in EVERY original tangent fibre.
No lowerCoordinate continuity/desired globalD smoothness is assumed. -/
theorem complexAssembledD_smooth_square (k : ℕ) (A : ComplexRaw x d n hn k)
    (hA : ComplexSmooth x d n hn k A) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ComplexSmooth x d n hn (k + 1) (complexAssembledD x d n hn k A) ∧
      ∀ p : ActualCapInterior x d n hn,
        complexAssembledD x d n hn (k + 1) (complexAssembledD x d n hn k A) p = 0 := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  have hS : ComplexSmooth x d n hn (k + 1) (complexAssembledD x d n hn k A) := by
    intro p
    let U := (chartAt E4 p).target
    have hlocal : ContDiffOn ℝ ∞ (extDerivWithin (complexCoordinate x d n hn k A p) U) U := by
      change ContDiffOn ℝ ∞ (fun z =>
        ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E4 ℂ
          (fderivWithin ℝ (complexCoordinate x d n hn k A p) U z)) U
      exact fixedDerivativeOperator_contDiffOn
        (V := E4 [⋀^Fin k]→L[ℝ] ℂ) (W := E4 [⋀^Fin (k + 1)]→L[ℝ] ℂ)
        (β := complexCoordinate x d n hn k A p) (U := U)
        (hU := (chartAt E4 p).open_target.uniqueDiffOn) (hβ := hA p)
        (A := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E4 ℂ)
    apply hlocal.congr
    intro z hz
    exact complexAssembledD_coordinate x d n hn k A hA p z hz
  have hSq : ∀ p : ActualCapInterior x d n hn,
      complexAssembledD x d n hn (k + 1) (complexAssembledD x d n hn k A) p = 0 := by
    intro p
    let c := chartAt E4 p
    let z := c p
    have hz : z ∈ c.target := c.map_source (mem_chart_source E4 p)
    have he : EqOn
        (complexCoordinate x d n hn (k + 1) (complexAssembledD x d n hn k A) p)
        (extDerivWithin (complexCoordinate x d n hn k A p) c.target) c.target :=
      fun w hw => complexAssembledD_coordinate x d n hn k A hA p w hw
    have hcl : z ∈ closure (interior c.target) := by
      rw [c.open_target.interior_eq]
      exact subset_closure hz
    have hzlocal : extDerivWithin
        (complexCoordinate x d n hn (k + 1) (complexAssembledD x d n hn k A) p) c.target z = 0 := by
      rw [extDerivWithin_congr' he hz]
      exact extDerivWithin_extDerivWithin_apply (hA p z hz) (by simp)
        c.open_target.uniqueDiffOn hcl hz
    change (extDerivWithin
        (complexCoordinate x d n hn (k + 1) (complexAssembledD x d n hn k A) p) c.target z).compContinuousLinearMap
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c p)) = 0
    rw [hzlocal]
    apply ContinuousAlternatingMap.ext
    intro v
    rfl
  exact ⟨hS,hSq⟩

end KnotHolonomy.ContractRevision20261114.ActualCapComplexGlobalD029
