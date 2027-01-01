import P015OutgoingOriginalEndMetric
import P015OutgoingAcceptedLiftMetric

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
open KnotHolonomy.ContractRevision20261020 NativeProductEndSmoothOneForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)

/-- Actual open-time tangent coordinates retain derivative one under translation. -/
theorem positiveTime_affine_mfderiv
    (t₀ t₁ : M → Completion.PositiveTime)
    (h₀ : ContMDiff I 𝓘(ℝ,ℝ) ∞ t₀) (h₁ : ContMDiff I 𝓘(ℝ,ℝ) ∞ t₁)
    (c : ℝ) (ht : ∀ z, (t₁ z).val=(t₀ z).val+c) (z : M) :
    mfderiv I 𝓘(ℝ,ℝ) t₁ z = mfderiv I 𝓘(ℝ,ℝ) t₀ z := by
  have hi := contMDiff_subtype_val (I:=𝓘(ℝ,ℝ)) (n:=∞) (U:=Completion.positiveTimeOpen)
  have hD₀ := mfderiv_comp z ((hi (t₀ z)).mdifferentiableAt (by simp))
    ((h₀ z).mdifferentiableAt (by simp))
  have hD₁ := mfderiv_comp z ((hi (t₁ z)).mdifferentiableAt (by simp))
    ((h₁ z).mdifferentiableAt (by simp))
  rw [GC01.openSubtype_mfderiv_identity] at hD₀ hD₁
  change mfderiv I 𝓘(ℝ,ℝ) (fun w => (t₀ w).val) z = mfderiv I 𝓘(ℝ,ℝ) t₀ z at hD₀
  change mfderiv I 𝓘(ℝ,ℝ) (fun w => (t₁ w).val) z = mfderiv I 𝓘(ℝ,ℝ) t₁ z at hD₁
  have hval : (fun w => (t₁ w).val) = (fun w => (t₀ w).val+c) := funext ht
  have hadd := mfderiv_add (((hi.comp h₀) z).mdifferentiableAt (by simp))
    (mdifferentiableAt_const (I:=I) (c:=c) (x:=z))
  simp only [mfderiv_const,add_zero] at hadd
  change mfderiv I 𝓘(ℝ,ℝ) (fun w => (t₀ w).val+c) z =
    mfderiv I 𝓘(ℝ,ℝ) (fun w => (t₀ w).val) z at hadd
  rw [← hval] at hadd
  exact hD₁.symm.trans (hadd.trans hD₀)

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
variable (p₀ p₁ : M → UnitS3 × capAttachmentTimeOpen x d)
  (hr₀ : ∀ z, (p₀ z).1 ∉ range d.representative)
  (hr₁ : ∀ z, (p₁ z).1 ∉ range d.representative)
  (hp₀ : ContMDiff I ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ p₀)
  (hp₁ : ContMDiff I ((𝓡 3).prod 𝓘(ℝ,ℝ)) ∞ p₁)
  (c : ℝ) (hb : ∀ z, (p₁ z).1=(p₀ z).1)
  (ht : ∀ z, (p₁ z).2.val=(p₀ z).2.val+c)

include hp₀ hp₁ hb ht in
theorem outgoingOriginalEndParameter_affine_mfderiv (z : M) :
    mfderiv I Completion.ambientEndModel (outgoingOriginalEndParameter x d p₁ hr₁) z =
      mfderiv I Completion.ambientEndModel (outgoingOriginalEndParameter x d p₀ hr₀) z := by
  let b₀ := outgoingRegularSphereParameter x d p₀ hr₀
  let b₁ := outgoingRegularSphereParameter x d p₁ hr₁
  let t₀ := fun w => capAttachmentShift x d (p₀ w).2
  let t₁ := fun w => capAttachmentShift x d (p₁ w).2
  have hs₀ := outgoingRegularSphereParameter_smooth x d I p₀ hr₀ hp₀
  have hs₁ := outgoingRegularSphereParameter_smooth x d I p₁ hr₁ hp₁
  have htb₀ := (originalAttachmentShift_smooth x d).comp hp₀.snd
  have htb₁ := (originalAttachmentShift_smooth x d).comp hp₁.snd
  have hbeq : b₁ = b₀ := funext (fun w => Subtype.ext (hb w))
  have hteq : ∀ w, (t₁ w).val=(t₀ w).val+c := by
    intro w
    change 2+(p₁ w).2.val=2+(p₀ w).2.val+c
    rw [ht]
    ring
  have hDt := positiveTime_affine_mfderiv I t₀ t₁ htb₀ htb₁ c hteq z
  change mfderiv I Completion.ambientEndModel (fun w => (b₁ w,t₁ w)) z =
    mfderiv I Completion.ambientEndModel (fun w => (b₀ w,t₀ w)) z
  erw [mfderiv_prodMk ((hs₁ z).mdifferentiableAt (by simp)) ((htb₁ z).mdifferentiableAt (by simp)),
    mfderiv_prodMk ((hs₀ z).mdifferentiableAt (by simp)) ((htb₀ z).mdifferentiableAt (by simp)),
    hbeq,hDt]
  change (mfderiv I (𝓡 3) b₁ z).prod (mfderiv I 𝓘(ℝ,ℝ) t₀ z) =
    (mfderiv I (𝓡 3) b₀ z).prod (mfderiv I 𝓘(ℝ,ℝ) t₀ z)
  rw [hbeq]

include hp₀ hp₁ hb ht in
/-- Translation of the original raw clock preserves the original physical metric
for every smooth regular parameterization, even if it is not injective. -/
theorem outgoingOriginalEndParameter_affine_metric {n : ℕ}
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    smoothTensorPullback I (𝓡 4)
      (nativeProductEndPoint S.completion true ∘ outgoingOriginalEndParameter x d p₁ hr₁)
      S.metricData.metric.tensor =
    smoothTensorPullback I (𝓡 4)
      (nativeProductEndPoint S.completion true ∘ outgoingOriginalEndParameter x d p₀ hr₀)
      S.metricData.metric.tensor := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  funext z
  ext u v
  rw [outgoingOriginalEndParameter_metric x d I p₁ hr₁ S hS hp₁,
    outgoingOriginalEndParameter_metric x d I p₀ hr₀ S hS hp₀]
  have hboundary : outgoingRegularSphereParameter x d p₁ hr₁ z =
      outgoingRegularSphereParameter x d p₀ hr₀ z := Subtype.ext (hb z)
  have hD := outgoingOriginalEndParameter_affine_mfderiv I x d p₀ p₁ hr₀ hr₁ hp₀ hp₁ c hb ht z
  rw [hboundary,hD]
  rfl

#print axioms outgoingOriginalEndParameter_affine_metric

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingRegularMetric
