import KnotHolonomy.ContractRevision20261110.SourceNativeIncomingProductMetric001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootMetric001

/-!
The independent incoming root-ball metric agrees with the SAME original
physical metric on the actual punctured collar. The map to the original
completion is the literal incoming overlap after C_n. Its time is 2+t,
its normal radius is the original innerRadius, and its side is false.
No nonlinear original-atlas lift, inverse, or smoothness premise is used.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function Filter Topology Manifold Metric Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootMetricMatch001

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261020.NativeProductEndSmoothOneForm
open KnotHolonomy.ContractRevision20261109.SourceEndpointContracts
open KnotHolonomy.ContractRevision20261109.SourceActualCapCoveredCollar
open KnotHolonomy.ContractRevision20261109.SourceActualCapNativeFullMetric
open KnotHolonomy.ContractRevision20261109.SourceSmoothTensorPullback
open SourceActualCapAttachment SourceActualCapAttachmentSmooth
open SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001
open SourceActualIncomingBallNative001 SourceActualIncomingRootTube001
open SourceActualIncomingRootCollar001 SourceActualIncomingRootMetric001
open SourceNativeIncomingProductMetric001 SourceNativeLiftCoordinates

local instance : Fact (Module.finrank ℝ KnotHolonomy.Dots.SharedGeometry.E4 = 3 + 1) :=
  ⟨by simp [KnotHolonomy.Dots.SharedGeometry.E4]⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (s₀ : Circle)

def incomingRootMetricPuncturedTube : TopologicalSpace.Opens Source where
  carrier := {q | q ∈ incomingRootTubeDomain s₀ ∧
    q ∈ nativeTubeSourceOpen unknotRepresentative ∧ ‖q.2‖ < innerRadius unknotRepresentative}
  is_open' := (incomingRootTubeDomain s₀).isOpen.inter
    ((nativeTubeSourceOpen unknotRepresentative).isOpen.inter
      (isOpen_lt continuous_snd.norm continuous_const))

abbrev IncomingRootMetricPuncturedSource :=
  incomingRootMetricPuncturedTube s₀ × capAttachmentTimeOpen x d

def incomingMetricToRoot (q : IncomingRootMetricPuncturedSource x d s₀) :
    IncomingRootCollarSource x d s₀ :=
  (⟨q.1.val, q.1.property.1⟩, q.2)

theorem incomingMetricToRoot_smooth :
    ContMDiff IncomingRootCollarModel IncomingRootCollarModel ∞
      (incomingMetricToRoot x d s₀) := by
  have h : ContMDiff sourceModel sourceModel ∞
      (fun q : incomingRootMetricPuncturedTube s₀ =>
        (⟨q.val, q.property.1⟩ : incomingRootTubeDomain s₀)) := by
    apply (ContMDiff.subtypeVal_comp_iff (incomingRootTubeDomain s₀) _).mp
    exact contMDiff_subtype_val
  exact (h.comp contMDiff_fst).prodMk contMDiff_snd

def incomingMetricToCovered (q : IncomingRootMetricPuncturedSource x d s₀) :
    OriginalIncomingCoveredProductSource x d :=
  (⟨q.1.val, q.1.property.2.1⟩, capAttachmentShift x d q.2)

theorem incomingMetricToCovered_smooth :
    ContMDiff IncomingRootCollarModel OriginalIncomingCoveredProductModel ∞
      (incomingMetricToCovered x d s₀) := by
  have h : ContMDiff sourceModel sourceModel ∞
      (fun q : incomingRootMetricPuncturedTube s₀ =>
        (⟨q.val, q.property.2.1⟩ : nativeTubeSourceOpen unknotRepresentative)) := by
    apply (ContMDiff.subtypeVal_comp_iff (nativeTubeSourceOpen unknotRepresentative) _).mp
    exact contMDiff_subtype_val
  exact (h.comp contMDiff_fst).prodMk ((capAttachmentShift_smooth x d).comp contMDiff_snd)

def incomingFullTimeShift (q : NativeFullCollarSource) : NativeFullCollarSource :=
  (q.1, 2 + q.2)

theorem incomingFullTimeShift_smooth :
    ContMDiff CoveredCollarModel CoveredCollarModel ∞ incomingFullTimeShift :=
  contMDiff_fst.prodMk (contMDiff_const.add contMDiff_snd)

theorem incomingFullTimeShift_derivative (q : NativeFullCollarSource)
    (u : TangentSpace CoveredCollarModel q) :
    mfderiv CoveredCollarModel CoveredCollarModel incomingFullTimeShift q u = u := by
  have hp := mfderiv_prodMk
    (I := CoveredCollarModel) (I' := sourceModel) (I'' := 𝓘(ℝ, ℝ))
    (f := fun p : NativeFullCollarSource => p.1)
    (g := fun p : NativeFullCollarSource => (2 : ℝ) + p.2)
    (x := q) mdifferentiableAt_fst (mdifferentiableAt_const.add mdifferentiableAt_snd)
  refine (congrArg (fun L => L u) hp).trans ?_
  change ((mfderiv CoveredCollarModel sourceModel Prod.fst q) u,
    (mfderiv CoveredCollarModel 𝓘(ℝ, ℝ) (fun p : NativeFullCollarSource => 2 + p.2) q) u) = u
  apply Prod.ext
  · rw [mfderiv_fst]
    rfl
  · change (mfderiv CoveredCollarModel 𝓘(ℝ, ℝ)
      ((fun _ : NativeFullCollarSource => (2 : ℝ)) + Prod.snd) q) u = u.2
    have hc : MDifferentiableAt CoveredCollarModel 𝓘(ℝ, ℝ)
        (fun _ : NativeFullCollarSource => (2 : ℝ)) q := mdifferentiableAt_const
    have hs : MDifferentiableAt CoveredCollarModel 𝓘(ℝ, ℝ)
        (Prod.snd : NativeFullCollarSource → ℝ) q := mdifferentiableAt_snd
    rw [mfderiv_add hc hs, ContinuousLinearMap.add_apply, mfderiv_const,
      ContinuousLinearMap.zero_apply, zero_add, mfderiv_snd]
    rfl

theorem incomingMetricFull_derivative (q : IncomingRootMetricPuncturedSource x d s₀)
    (u : TangentSpace IncomingRootCollarModel q) :
    mfderiv OriginalIncomingCoveredProductModel CoveredCollarModel
      (originalIncomingCoveredFullInclusion x d) (incomingMetricToCovered x d s₀ q)
      (mfderiv IncomingRootCollarModel OriginalIncomingCoveredProductModel
        (incomingMetricToCovered x d s₀) q u) =
    mfderiv IncomingRootCollarModel CoveredCollarModel
      (incomingRootFullInclusion x d s₀) (incomingMetricToRoot x d s₀ q)
      (mfderiv IncomingRootCollarModel IncomingRootCollarModel
        (incomingMetricToRoot x d s₀) q u) := by
  let F := incomingRootFullInclusion x d s₀ ∘ incomingMetricToRoot x d s₀
  have hF : ContMDiff IncomingRootCollarModel CoveredCollarModel ∞ F :=
    (incomingRootFullInclusion_smooth x d s₀).comp (incomingMetricToRoot_smooth x d s₀)
  have hleft := mfderiv_comp q
    ((originalIncomingCoveredFullInclusion_smooth x d _).mdifferentiableAt (by simp))
    ((incomingMetricToCovered_smooth x d s₀ q).mdifferentiableAt (by simp))
  have hright := mfderiv_comp q
    ((incomingRootFullInclusion_smooth x d s₀ _).mdifferentiableAt (by simp))
    ((incomingMetricToRoot_smooth x d s₀ q).mdifferentiableAt (by simp))
  have hshift := mfderiv_comp q
    ((incomingFullTimeShift_smooth _).mdifferentiableAt (by simp))
    ((hF q).mdifferentiableAt (by simp))
  have heq : originalIncomingCoveredFullInclusion x d ∘ incomingMetricToCovered x d s₀ =
      incomingFullTimeShift ∘ F := rfl
  have hl := congrArg (fun L => L u) hleft
  have hr := congrArg (fun L => L u) hright
  have hs := congrArg (fun L => L u) hshift
  rw [heq] at hl
  exact hl.symm.trans (hs.trans ((incomingFullTimeShift_derivative _ _).trans hr))

variable (n : ℕ) (hn : 0 < n)

def incomingMetricRootPoint (q : IncomingRootMetricPuncturedSource x d s₀) :
    incomingRootCollarImage x d n hn s₀ :=
  incomingRootCollarDiffeomorph x d n hn s₀ (incomingMetricToRoot x d s₀ q)

theorem incomingMetricRootPoint_smooth :
    ContMDiff IncomingRootCollarModel (𝓡 4) ∞ (incomingMetricRootPoint x d s₀ n hn) :=
  (incomingRootCollarDiffeomorph x d n hn s₀).contMDiff.comp
    (incomingMetricToRoot_smooth x d s₀)

theorem incomingMetricRootPoint_projection (q : IncomingRootMetricPuncturedSource x d s₀) :
    incomingNativeBallMap n (incomingMetricRootPoint x d s₀ n hn q).val =
      incomingAttachmentCapPoint x d
        ((nativeTubeCoveredParam unknotRepresentative n (incomingMetricToCovered x d s₀ q).1).val,
          q.2) := by
  apply Subtype.ext
  change incomingNativeCover n
    (incomingRootCollarPoint x d n hn s₀ (incomingMetricToRoot x d s₀ q)).val = _
  rw [incomingRootCollarPoint_projection]
  have he := originalNormalCover_complex_readback n
    (Complex.orthonormalBasisOneI.repr.symm q.1.val.2)
  rw [Complex.orthonormalBasisOneI.repr.apply_symm_apply] at he
  dsimp only [incomingMetricToRoot, incomingMetricToCovered]
  rw [← he]
  rfl

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw d.disk nu omega) (hS : S.GeometryConditions)

def incomingMetricPhysicalPoint (q : IncomingRootMetricPuncturedSource x d s₀) :
    ASDGeometry.Complement S.completion :=
  originalIncomingCoveredPhysical x d S (incomingMetricToCovered x d s₀ q)

theorem incomingMetricPhysicalPoint_smooth :
    ContMDiff IncomingRootCollarModel (𝓡 4) ∞ (incomingMetricPhysicalPoint x d s₀ S) :=
  (originalIncomingCoveredPhysical_smooth x d S).comp (incomingMetricToCovered_smooth x d s₀)

theorem incomingMetricPhysicalPoint_readback (hnu : 0 < nu)
    (q : IncomingRootMetricPuncturedSource x d s₀) :
    incomingNativeBallMap nu (incomingMetricRootPoint x d s₀ nu hnu q).val ∈
        (actualIncomingOverlap x d S.completion).source ∧
      (incomingMetricPhysicalPoint x d s₀ S q).val =
        (actualIncomingOverlap x d S.completion
          (incomingNativeBallMap nu (incomingMetricRootPoint x d s₀ nu hnu q).val)).val := by
  rw [incomingMetricRootPoint_projection]
  constructor
  · rw [actualIncomingOverlap_source]
    exact ⟨_, rfl⟩
  · rw [actualIncomingOverlap_on]
    rfl

/- A genuine isometry of the actual covered physical maps. All tangent
vectors are quantified after the same punctured source point and charts.
The source tensor is already smooth and positive on the whole axis. -/
include hS in
theorem incomingRootBallTensor_original_metric (hnu : 0 < nu)
    (q : IncomingRootMetricPuncturedSource x d s₀)
    (u v : TangentSpace IncomingRootCollarModel q) :
    incomingRootBallTensor x d s₀ nu hnu (incomingMetricRootPoint x d s₀ nu hnu q)
      (mfderiv IncomingRootCollarModel (𝓡 4) (incomingMetricRootPoint x d s₀ nu hnu) q u)
      (mfderiv IncomingRootCollarModel (𝓡 4) (incomingMetricRootPoint x d s₀ nu hnu) q v) =
    S.metricData.metric.tensor (incomingMetricPhysicalPoint x d s₀ S q)
      (mfderiv IncomingRootCollarModel (𝓡 4) (incomingMetricPhysicalPoint x d s₀ S) q u)
      (mfderiv IncomingRootCollarModel (𝓡 4) (incomingMetricPhysicalPoint x d s₀ S) q v) := by
  let i := incomingMetricToRoot x d s₀
  let p := incomingMetricToCovered x d s₀
  let e := incomingRootCollarDiffeomorph x d nu hnu s₀
  have hDi := ((incomingMetricToRoot_smooth x d s₀ q).mdifferentiableAt (by simp))
  have hDp := ((incomingMetricToCovered_smooth x d s₀ q).mdifferentiableAt (by simp))
  have hDe := (e.contMDiff (i q)).mdifferentiableAt (by simp)
  have hDf := (originalIncomingCoveredPhysical_smooth x d S (p q)).mdifferentiableAt (by simp)
  have hDroot := mfderiv_comp q hDe hDi
  have hDphysical := mfderiv_comp q hDf hDp
  have hroot := congrArg
    (fun T => T (i q)
      (mfderiv IncomingRootCollarModel IncomingRootCollarModel i q u)
      (mfderiv IncomingRootCollarModel IncomingRootCollarModel i q v))
    (incomingRootBallTensor_pullback x d s₀ nu hnu)
  rw [smoothTensorPullback_apply] at hroot
  have ht : 1 < (p q).2.val := by
    change 1 < 2 + q.2.val
    linarith [q.2.property.1]
  have hp := originalIncomingCoveredPhysical_metric x d S hS (p q) ht
    q.1.property.2.2.le
    (mfderiv IncomingRootCollarModel OriginalIncomingCoveredProductModel p q u)
    (mfderiv IncomingRootCollarModel OriginalIncomingCoveredProductModel p q v)
  change incomingRootBallTensor x d s₀ nu hnu (e (i q))
      (mfderiv IncomingRootCollarModel (𝓡 4) (e ∘ i) q u)
      (mfderiv IncomingRootCollarModel (𝓡 4) (e ∘ i) q v) =
    S.metricData.metric.tensor (originalIncomingCoveredPhysical x d S (p q))
      (mfderiv IncomingRootCollarModel (𝓡 4) (originalIncomingCoveredPhysical x d S ∘ p) q u)
      (mfderiv IncomingRootCollarModel (𝓡 4) (originalIncomingCoveredPhysical x d S ∘ p) q v)
  rw [hDroot, hDphysical]
  change incomingRootBallTensor x d s₀ nu hnu (e (i q))
      (mfderiv IncomingRootCollarModel (𝓡 4) e (i q)
        (mfderiv IncomingRootCollarModel IncomingRootCollarModel i q u))
      (mfderiv IncomingRootCollarModel (𝓡 4) e (i q)
        (mfderiv IncomingRootCollarModel IncomingRootCollarModel i q v)) =
    S.metricData.metric.tensor (originalIncomingCoveredPhysical x d S (p q))
      (mfderiv OriginalIncomingCoveredProductModel (𝓡 4) (originalIncomingCoveredPhysical x d S) (p q)
        (mfderiv IncomingRootCollarModel OriginalIncomingCoveredProductModel p q u))
      (mfderiv OriginalIncomingCoveredProductModel (𝓡 4) (originalIncomingCoveredPhysical x d S) (p q)
        (mfderiv IncomingRootCollarModel OriginalIncomingCoveredProductModel p q v))
  rw [hroot, hp]
  rw [incomingMetricFull_derivative, incomingMetricFull_derivative]
  rfl

#print axioms incomingMetricPhysicalPoint_readback
#print axioms incomingRootBallTensor_original_metric

end KnotHolonomy.ContractRevision20261110.SourceActualIncomingRootMetricMatch001
end
