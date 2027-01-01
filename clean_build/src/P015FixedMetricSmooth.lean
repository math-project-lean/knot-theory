import P015IncomingFixedProductGeometry
import P015OutgoingMetricCompatibility

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Function Filter Topology
open scoped ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open SourceChartMetricDensity SourceMetricChartCoefficients
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open GG41 GG41Product GG41ProductMeasure GG41IncomingMeasure GC01

/-- Smoothness of the entire two-slot tensor follows from the original metric
coefficient theorem in any finite-dimensional native boundary model. -/
theorem originalMetricChartTensor_smooth {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold (modelWithCornersSelf ℝ E) ∞ M]
    (g : (y : M) → TangentSpace (modelWithCornersSelf ℝ E) y →L[ℝ]
      TangentSpace (modelWithCornersSelf ℝ E) y →L[ℝ] ℝ)
    (hsy : ∀ y u v, g y u v = g y v u)
    (hq : ContMDiff (modelWithCornersSelf ℝ E).tangent (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : TangentBundle (modelWithCornersSelf ℝ E) M => g z.proj z.snd z.snd)) (p : M) :
    ContDiffOn ℝ ∞ (metricChartTensor (modelWithCornersSelf ℝ E) g p) (chartAt E p).target := by
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  exact contMDiffOn_iff_contDiffOn.mp
    (metricChartCoefficient_smooth (modelWithCornersSelf ℝ E) g hsy hq p u v)

/-- The raw-time product operation preserves the complete tensor's smoothness. -/
theorem productForm_smoothOn (A : BoundaryCoord → BoundaryForm) (U : Set BoundaryCoord)
    (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun p : GG41Product.Model => productForm (A p.1)) (U ×ˢ (univ : Set ℝ)) := by
  have hs : ContDiffOn ℝ ∞ (fun p : GG41Product.Model => A p.1) (U ×ˢ (univ : Set ℝ)) :=
    hA.comp contDiffOn_fst (fun _ hp => hp.1)
  apply contDiffOn_clm_apply.mpr
  intro u
  apply contDiffOn_clm_apply.mpr
  intro v
  exact ((hs.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add contDiffOn_const

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)

/-- Actual fixed outgoing inverse-chart metric, not the point-centered tensor,
is C∞ on its whole original target. -/
theorem outgoingFixedBoundaryForm_smooth
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hsy : ∀ y u v, g y u v = g y v u) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4).tangent (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : TangentBundle (modelWithCornersEuclideanHalfSpace 4) (CapFilledCarrier x d n) =>
        g z.proj z.snd z.snd) →
    ∀ i : OutgoingChartIndex x d n hn,
      ContDiffOn ℝ ∞ (outgoingFixedBoundaryForm x d n hn g i)
        (outgoingFixedBoundaryChart x d n hn i).target := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro hq i
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  have hs := originalMetricChartTensor_smooth (originalBoundaryMetric x d n hn g)
    (originalBoundaryMetric_symmetric x d n hn g hsy)
    (originalBoundaryMetric_quadratic_smooth x d n hn g hq) i.val
  have htarget : (chartAt BoundaryCoord i.val).target =
      (outgoingFixedBoundaryChart x d n hn i).target := by
    rw [outgoingFixedBoundaryChart,outgoingBoundaryChart_target]
    rfl
  rw [htarget] at hs
  exact hs.congr (fun u hu => (originalBoundaryMetric_chartTensor x d n hn g i u hu).symm)

theorem outgoingProductMetric_smooth
    (g : CapFilledCarrier x d n → E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (hsy : ∀ y u v, g y u v = g y v u) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ContMDiff (modelWithCornersEuclideanHalfSpace 4).tangent (modelWithCornersSelf ℝ ℝ) ∞
      (fun z : TangentBundle (modelWithCornersEuclideanHalfSpace 4) (CapFilledCarrier x d n) =>
        g z.proj z.snd z.snd) →
    ∀ i : OutgoingChartIndex x d n hn,
      ContDiffOn ℝ ∞ (outgoingProductMetric x d n hn g i)
        ((outgoingFixedBoundaryChart x d n hn i).target ×ˢ (univ : Set ℝ)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro hq i
  exact productForm_smoothOn _ _ (outgoingFixedBoundaryForm_smooth x d n hn g hsy hq i)

universe u
variable (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)

include hS in
/-- The actual full native incoming fixed chart includes the E3-to-coordinate
norm equivalence in both derivative slots. -/
theorem incomingFixedBoundaryForm_smooth (i : IncomingChartIndex) :
    ContDiffOn ℝ ∞ (incomingFixedBoundaryForm x d S hn i) (incomingFixedBoundaryChart i).target := by
  have hs := originalMetricChartTensor_smooth (incomingNativeBoundaryTensor x d S hn)
    (incomingNativeBoundaryTensor_symmetric x d S hn)
    (incomingNativeBoundaryTensor_quadratic_smooth x d S hn hS) i.val
  have hmem : MapsTo incomingBoundaryCoordinateEquiv.symm (incomingFixedBoundaryChart i).target
      (chartAt NativeBoundaryCoord i.val).target := by
    intro u hu
    simpa only [incomingFixedBoundaryChart,incomingBoundaryChart_target,mem_preimage] using hu
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w
  have he : ContDiffOn ℝ ∞
      (fun u => metricChartTensor (𝓡 3) (incomingNativeBoundaryTensor x d S hn) i.val
        (incomingBoundaryCoordinateEquiv.symm u)
        (incomingBoundaryCoordinateEquiv.symm v) (incomingBoundaryCoordinateEquiv.symm w))
      (incomingFixedBoundaryChart i).target :=
    ((hs.clm_apply contDiffOn_const).clm_apply contDiffOn_const).comp
      incomingBoundaryCoordinateEquiv.symm.contDiff.contDiffOn hmem
  apply he.congr
  intro u hu
  simp only [incomingFixedBoundaryForm_apply,incomingFixedBoundaryTangent_split i u hu]
  rfl

include hS in
theorem incomingProductMetric_smooth (i : IncomingChartIndex) :
    ContDiffOn ℝ ∞ (incomingProductMetric x d S hn i)
      ((incomingFixedBoundaryChart i).target ×ˢ (univ : Set ℝ)) :=
  productForm_smoothOn _ _ (incomingFixedBoundaryForm_smooth x d n hn S hS i)

#print axioms outgoingFixedBoundaryForm_smooth
#print axioms incomingFixedBoundaryForm_smooth
#print axioms outgoingProductMetric_smooth
#print axioms incomingProductMetric_smooth

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
