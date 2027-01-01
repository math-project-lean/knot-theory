import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG01Data

import HistoricalOriginalParameterC1
import HistoricalOriginalRetainedLift
set_option maxHeartbeats 2500000
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
set_option allowUnsafeReducibility true in
attribute [local reducible] ActualOutgoingFilledSeam punctBox axisPlane
set_option warn.classDefReducibility false in
attribute [local instance] incomingNativeSeamTopology
theorem outgoing751_historical_actual_signed_retained_native_slots
    (hn : 0<n) (hS : S.GeometryConditions) (pos : PositiveNormalConvention S) (β : ℝ)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion true)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ r : ℝ, 0<r ∧ ∃ U : Set (ActualOutgoingFilledSeam x d n), IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
    ∀ ζ : ℝ → U, Continuous ζ →
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 (fun t=>originalCollarAmbient x d S.completion true (ζ t).val.val.1) →
      (∀ t,(ζ t).val.val.1.2.val < β) →
      let y := fun t=>origPunctPos (E.symm (ζ t))
      ContDiff ℝ 1 y ∧ ∃ l : ℝ → retainedOriginalComplementOpen x d S.completion β,
        ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 l ∧
        (∀ t,(actualRetainedOriginalPoint x d n S β (l t)).val=
          originalCollarAmbient x d S.completion true (ζ t).val.val.1) ∧
        (∀ t u v,actualRetainedMetricTensor x d n S β (l t)
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) l t u) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) l t v)=
          actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
            (y t) (fderiv ℝ y t u) (fderiv ℝ y t v)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨r,hr,U,hu,E,B,inv,_,_⟩ := (GG01Data.ofActual x d n hn S hS pos).outgoing p a ha hp
  refine ⟨r,hr,U,hu,E,?_⟩
  intro ζ cz hs below
  let y := fun t=>origPunctPos (E.symm (ζ t))
  have off (t) : y t∈OffAxisSource n (S.atlas.charts p).chart := (B (E.symm (ζ t))).2.1
  have same (t) : originalCollarAmbient x d S.completion true (ζ t).val.val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (y t) := (inv (ζ t)).symm
  have cy : ContDiff ℝ 1 y := contDiff_iff_contDiffAt.mpr (fun t=>by
    apply retainedOriginalLift_C1_recognition x d S hn p y t off
      (origPunctPos_continuous.continuousAt.comp (E.symm.continuous.continuousAt.comp cz.continuousAt))
    have eq : (fun t=>uniformizingMap S.completion n (S.atlas.charts p).chart (y t)) =
      (fun t=>originalCollarAmbient x d S.completion true (ζ t).val.val.1) := funext (fun t=>same t |>.symm)
    rw [eq]; exact hs.contMDiffAt)
  have hk := postedLiteralBothOriginalParametersC1 x d S p true y (fun t=>(ζ t).val.val.1) off same cy
  have regular (t) := (B (E.symm (ζ t))).1
  have rg : ∀ t, ((ζ t).val).val.2 ∉ range (capBranchInclusion x d n) := by
    intro t
    simpa only [E.apply_symm_apply] using regular t
  obtain ⟨l,hl,_,hb⟩ := outgoingOriginalRegularArcHasGenuineC1RetainedLift x d S.completion n β
    (fun t=>(ζ t).val) rg below hk
  have hb' (t) : (actualRetainedOriginalPoint x d n S β (l t)).val =
      originalCollarAmbient x d S.completion true (ζ t).val.val.1 := by
    change (l t).val.val.val = _
    rw [hb t]
    rfl
  refine ⟨cy,l,hl,hb',?_⟩
  intro t u v
  apply retainedParameter732_both_slots x d S hS β p y l off
    (fun t=>(hb' t).trans (same t)) t ((cy.differentiable (by simp)).differentiableAt)
    (hl.contMDiffAt.mdifferentiableAt (by simp)) u v
#print axioms outgoing751_historical_actual_signed_retained_native_slots
theorem incoming751_historical_actual_signed_retained_native_slots
    (hn : 0<n) (hS : S.GeometryConditions) (pos : PositiveNormalConvention S) (β : ℝ)
    (p : Completion.Surface d.disk) (a : axisPlane)
    (ha : a.val∈(S.atlas.charts p).chart.chart.source)
    (hp : (S.atlas.charts p).chart.chart a.val∈range (originalCollarAmbient x d S.completion false)) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ r : ℝ, 0<r ∧ ∃ U : Set (IncomingNativeFilledSeam x d n), IsOpen U ∧
    ∃ E : punctBox (a:=a) (R:=r) ≃ₜ U,
    ∀ ζ : ℝ → U, Continuous ζ →
      ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 (fun t=>originalCollarAmbient x d S.completion false (ζ t).val.val.1) →
      (∀ t,(ζ t).val.val.1.2.val < β) →
      let y := fun t=>origPunctPos (E.symm (ζ t))
      ContDiff ℝ 1 y ∧ ∃ l : ℝ → retainedOriginalComplementOpen x d S.completion β,
        ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) 1 l ∧
        (∀ t,(actualRetainedOriginalPoint x d n S β (l t)).val=
          originalCollarAmbient x d S.completion false (ζ t).val.val.1) ∧
        (∀ t u v,actualRetainedMetricTensor x d n S β (l t)
          (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) l t u) (mfderiv 𝓘(ℝ,ℝ) (𝓡 4) l t v)=
          actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
            (y t) (fderiv ℝ y t u) (fderiv ℝ y t v)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨r,hr,U,hu,E,B,inv,_,_⟩ := (GG01Data.ofActual x d n hn S hS pos).incoming p a ha hp
  refine ⟨r,hr,U,hu,E,?_⟩
  intro ζ cz hs below
  let y := fun t=>origPunctPos (E.symm (ζ t))
  have off (t) : y t∈OffAxisSource n (S.atlas.charts p).chart := (B (E.symm (ζ t))).2.1
  have same (t) : originalCollarAmbient x d S.completion false (ζ t).val.val.1=
      uniformizingMap S.completion n (S.atlas.charts p).chart (y t) := (inv (ζ t)).symm
  have cy : ContDiff ℝ 1 y := contDiff_iff_contDiffAt.mpr (fun t=>by
    apply retainedOriginalLift_C1_recognition x d S hn p y t off
      (origPunctPos_continuous.continuousAt.comp (E.symm.continuous.continuousAt.comp cz.continuousAt))
    have eq : (fun t=>uniformizingMap S.completion n (S.atlas.charts p).chart (y t)) =
      (fun t=>originalCollarAmbient x d S.completion false (ζ t).val.val.1) := funext (fun t=>same t |>.symm)
    rw [eq]; exact hs.contMDiffAt)
  have hk := postedLiteralBothOriginalParametersC1 x d S p false y (fun t=>(ζ t).val.val.1) off same cy
  have regular (t) := (B (E.symm (ζ t))).1
  have rg : ∀ t, ((ζ t).val).val.2 ≠ 0 := by
    intro t
    simpa only [E.apply_symm_apply] using regular t
  obtain ⟨l,hl,_,hb⟩ := incomingOriginalRegularArcHasGenuineC1RetainedLift x d S.completion n β
    (fun t=>(ζ t).val) rg below hk
  have hb' (t) : (actualRetainedOriginalPoint x d n S β (l t)).val =
      originalCollarAmbient x d S.completion false (ζ t).val.val.1 := by
    change (l t).val.val.val = _
    rw [hb t]
    rfl
  refine ⟨cy,l,hl,hb',?_⟩
  intro t u v
  apply retainedParameter732_both_slots x d S hS β p y l off
    (fun t=>(hb' t).trans (same t)) t ((cy.differentiable (by simp)).differentiableAt)
    (hl.contMDiffAt.mdifferentiableAt (by simp)) u v
#print axioms incoming751_historical_actual_signed_retained_native_slots
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
