import KnotHolonomy.ContractRevision20261114.ActualCapProductChartExteriorNaturality075
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
SOURCE-FIRST / UNBUILT. Child Lean/import/probe/compiler0.

On the SAME old012 product-form carrier, globalD preserves the explicit
chart C-infinity criterion and its square is intrinsically zero at EVERY
point. The only global assembly used is the DERIVED016 chart readback,
not a smooth choice of point-dependent charts. The stock open-set C-infinity
iff for fderivWithin and the genuine unscaled alternatizeUncurryFinCLM
produce derivative smoothness. No desired D-smoothness or d-square premise.

The pointwise square is zero as the actual tangent CAM, not merely its
integral/coefficient. A Zero/Module/ChainComplex API on the old raw subtype
is not silently assumed. No original covariant-native/fibre-Gamma/incoming/
physical-measure or arbitrary retained-connection flatness claim follows.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators


-- One bounded native-API readout, only when the parent executes this production.
set_option pp.universes true in
#check @ContinuousLinearMap.contDiff

namespace KnotHolonomy.ContractRevision20261114.ActualCapProductGlobalDSmoothSquare075
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCapInteriorModel
open KnotHolonomy.ContractRevision20261114.ActualCapInteriorProductForms075
open KnotHolonomy.ContractRevision20261114.ActualCapProductChartExteriorNaturality075

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The operator calculation is performed with OPAQUE normed coefficient
spaces V/W first, so the CLM derivative carrier inherits their existing
normed dictionaries rather than capturing a topological CAM dictionary.
This is only a private calculus helper; final public cap hypotheses do not
acquire V/W, a chosen operator, or a wanted derivative-smoothness premise. -/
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

/-- Smoothness of the ACTUAL old ChartExterior, from the full explicit
C-infinity criterion and the real normed alternating-uncurry operator. -/
private theorem chartExterior_contDiffOn (k : ℕ)
    (α : CapProductRawForm x d n hn k) (hα : CapProductFormSmooth x d n hn k α)
    (p : ActualCapInterior x d n hn) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ContDiffOn ℝ ∞ (capProductChartExterior x d n hn k α p) (chartAt E4 p).target := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  let U := (chartAt E4 p).target
  let β := capProductCoordinateForm x d n hn k α p
  change ContDiffOn ℝ ∞
    (fun z => ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E4 AdjointModel
      (fderivWithin ℝ β U z)) U
  exact fixedDerivativeOperator_contDiffOn β U
    (chartAt E4 p).open_target.uniqueDiffOn (hα p)
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E4 AdjointModel)

/-- GlobalD is genuinely smooth in the OLD explicit chart criterion.
No derivative of the chartAt chooser occurs. -/
theorem capProductGlobalD_smooth (k : ℕ)
    (α : CapProductRawForm x d n hn k) (hα : CapProductFormSmooth x d n hn k α) :
    CapProductFormSmooth x d n hn (k + 1) (capProductGlobalD x d n hn k α) := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  intro p
  apply (chartExterior_contDiffOn x d n hn k α hα p).congr
  intro z hz
  exact capProductGlobalD_coordinateForm x d n hn k α hα p z hz

/-- The constructed differential on the OLD genuine smooth-form subtype.
No replacement carrier, native D3/D4 declaration or quotient is introduced. -/
def capProductSmoothD (k : ℕ) (α : CapProductSmoothForm x d n hn k) :
    CapProductSmoothForm x d n hn (k + 1) :=
  ⟨capProductGlobalD x d n hn k α.val,
    capProductGlobalD_smooth x d n hn k α.val α.property⟩

/-- Intrinsic square-zero in EVERY actual tangent alternating fibre.
The pointwise formula also means equality to the zero raw family without
assuming any pre-existing Zero instance on the old raw-form definition. -/
theorem capProductGlobalD_sq_pointwise (k : ℕ)
    (α : CapProductRawForm x d n hn k) (hα : CapProductFormSmooth x d n hn k α) :
    letI := capInteriorEuclideanChartedSpace x d n hn
    ∀ y : ActualCapInterior x d n hn,
      capProductGlobalD x d n hn (k + 1) (capProductGlobalD x d n hn k α) y = 0 := by
  letI := capInteriorEuclideanChartedSpace x d n hn
  letI := capInteriorEuclideanIsManifold x d n hn
  intro y
  let c := chartAt E4 y
  let z := c y
  have hz : z ∈ c.target := c.map_source (mem_chart_source E4 y)
  have he : EqOn
      (capProductCoordinateForm x d n hn (k + 1) (capProductGlobalD x d n hn k α) y)
      (capProductChartExterior x d n hn k α y) c.target :=
    fun w hw => capProductGlobalD_coordinateForm x d n hn k α hα y w hw
  have hcl : z ∈ closure (interior c.target) := by
    rw [c.open_target.interior_eq]
    exact subset_closure hz
  have hlocal : capProductChartExterior x d n hn (k + 1)
      (capProductGlobalD x d n hn k α) y z = 0 := by
    change extDerivWithin
      (capProductCoordinateForm x d n hn (k + 1) (capProductGlobalD x d n hn k α) y)
        c.target z = 0
    rw [extDerivWithin_congr' he hz]
    change extDerivWithin
      (extDerivWithin (capProductCoordinateForm x d n hn k α y) c.target) c.target z = 0
    exact extDerivWithin_extDerivWithin_apply (hα y z hz) (by simp)
      c.open_target.uniqueDiffOn hcl hz
  change (capProductChartExterior x d n hn (k + 1)
      (capProductGlobalD x d n hn k α) y z).compContinuousLinearMap
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap.comp
          (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,E4) c y)) = 0
  rw [hlocal]
  ext v
  rfl

end KnotHolonomy.ContractRevision20261114.ActualCapProductGlobalDSmoothSquare075
