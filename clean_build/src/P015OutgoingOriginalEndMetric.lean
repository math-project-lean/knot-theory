import P015OutgoingAcceptedRegularMetric

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold
open scoped ContDiff Topology Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingRegularMetric
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceSmoothTensorPullback
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover SourceActualTwoCapMetricPieces001
open KnotHolonomy.ContractRevision20261020 NativeProductEndSmoothOneForm NativeProductEndCoordinateChart

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)
  (p : M → UnitS3 × capAttachmentTimeOpen x d)
  (hreg : ∀ z, (p z).1 ∉ range d.representative)

def outgoingRegularSphereParameter (z : M) : Complement d.representative :=
  ⟨(p z).1,hreg z⟩

def outgoingOriginalEndParameter (z : M) :
    Complement d.representative × Completion.PositiveTime :=
  (outgoingRegularSphereParameter x d p hreg z,capAttachmentShift x d (p z).2)

theorem outgoingRegularSphereParameter_smooth
    (hp : ContMDiff I ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ p) :
    ContMDiff I (𝓡 3) ∞ (outgoingRegularSphereParameter x d p hreg) := by
  apply (ContMDiff.subtypeVal_comp_iff (complementOpen d.representative) _).mp
  exact hp.fst

theorem outgoingOriginalEndParameter_smooth
    (hp : ContMDiff I ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ p) :
    ContMDiff I Completion.ambientEndModel ∞ (outgoingOriginalEndParameter x d p hreg) :=
  (outgoingRegularSphereParameter_smooth x d I p hreg hp).prodMk
    ((originalAttachmentShift_smooth x d).comp hp.snd)

theorem outgoingOriginalEndParameter_time (z : M) :
    (outgoingOriginalEndParameter x d p hreg z).2.val = 2+(p z).2.val := rfl

theorem outgoingAcceptedRetainedPoint_original {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (β : ℝ) (hβ : ∀ z, (p z).2.val<β) :
    actualRetainedOriginalPoint x d n S β ∘
      outgoingAcceptedRetainedPoint x d p hreg S.completion β hβ =
    nativeProductEndPoint S.completion true ∘ outgoingOriginalEndParameter x d p hreg := by
  funext z
  apply Subtype.ext
  rfl

/-- The same original metric is exactly a product in its unchanged 2+s time.
The spatial tensor is evaluated on the actual original sphere-complement point. -/
theorem outgoingOriginalEndParameter_metric {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions)
    (hp : ContMDiff I ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ p) (z : M) (u v : TangentSpace I z) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    smoothTensorPullback I (𝓡 4)
      (nativeProductEndPoint S.completion true ∘ outgoingOriginalEndParameter x d p hreg)
      S.metricData.metric.tensor z u v =
    (mfderiv I Completion.ambientEndModel (outgoingOriginalEndParameter x d p hreg) z u).2 *
      (mfderiv I Completion.ambientEndModel (outgoingOriginalEndParameter x d p hreg) z v).2 +
    patchedConeInner d.representative (n:ℝ) (outgoingRegularSphereParameter x d p hreg z)
      (mfderiv I Completion.ambientEndModel (outgoingOriginalEndParameter x d p hreg) z u).1
      (mfderiv I Completion.ambientEndModel (outgoingOriginalEndParameter x d p hreg) z v).1 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let q := outgoingOriginalEndParameter x d p hreg
  have hq := outgoingOriginalEndParameter_smooth x d I p hreg hp
  rw [← smoothTensorPullback_comp I Completion.ambientEndModel (𝓡 4) q
    (nativeProductEndPoint S.completion true) S.metricData.metric.tensor
    (hq.mdifferentiable (by simp))
    ((nativeProductEndPoint_contMDiff S.completion true).mdifferentiable (by simp))]
  change S.metricData.metric.tensor (nativeProductEndPoint S.completion true (q z))
    (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint S.completion true) (q z)
      (mfderiv I Completion.ambientEndModel q z u))
    (mfderiv Completion.ambientEndModel (𝓡 4) (nativeProductEndPoint S.completion true) (q z)
      (mfderiv I Completion.ambientEndModel q z v)) = _
  apply nativeProductEndPoint_metric S.completion n S.metricData hS.metric true (q z)
  change 1 < 2+(p z).2.val
  have hpos := (p z).2.property.1
  linarith

#print axioms outgoingOriginalEndParameter_metric
#print axioms outgoingAcceptedRetainedPoint_original

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingRegularMetric
