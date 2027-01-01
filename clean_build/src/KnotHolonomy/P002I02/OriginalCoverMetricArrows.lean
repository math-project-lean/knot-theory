import KnotHolonomy.P002I02.OriginalCoverMetricReadout
import KnotHolonomy.P002I02.OriginalCoverArrows

/-! Actual metric covariance on the full original cover arrows. The
off-axis identity comes from the same physical metric and the previously
proved actual tangent chain rule; density extends it across the axis. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000

open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)

theorem originalPhysicalMetric_transport
    {q r : ASDGeometry.Complement S.completion} (h : q = r)
    (u v : TangentSpace (𝓡 4) q) :
    S.metricData.metric.tensor r (show TangentSpace (𝓡 4) r from h ▸ u)
      (show TangentSpace (𝓡 4) r from h ▸ v) = S.metricData.metric.tensor q u v := by
  cases h
  rfl

theorem originalFullCoverMetric_transition_offAxis (hS : S.GeometryConditions)
    (p q : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (hz : z.val ∈ F.change.source) (u v : Model 4) :
    originalFullCoverMetric S q (F.change z.val)
      (fderiv ℝ F.change z.val u) (fderiv ℝ F.change z.val v) =
      originalFullCoverMetric S p z.val u v := by
  have hu := originalOverlap_coverTangent S.bundle (S.atlas.charts p) (S.atlas.charts q)
    F z hz (originalTransitionPoint S p q F z hz) rfl u
  have hv := originalOverlap_coverTangent S.bundle (S.atlas.charts p) (S.atlas.charts q)
    F z hz (originalTransitionPoint S p q F z hz) rfl v
  have ht := originalPhysicalMetric_transport S (originalTransitionPoint_base S p q F z hz).symm
    (ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z u)
    (ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z v)
  dsimp only at hu hv
  rw [hu, hv] at ht
  exact ((originalFullCoverMetric_eq_original S hS q (originalTransitionPoint S p q F z hz)
    (fderiv ℝ F.change z.val u) (fderiv ℝ F.change z.val v)).trans ht).trans
      (originalFullCoverMetric_eq_original S hS p z u v).symm

theorem originalFullCoverMetric_transition (hS : S.GeometryConditions)
    (p q : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (x : Model 4) (hx : x ∈ F.change.source) (u v : Model 4) :
    originalFullCoverMetric S q (F.change x)
      (fderiv ℝ F.change x u) (fderiv ℝ F.change x v) =
      originalFullCoverMetric S p x u v := by
  have hF := F.smooth.continuousOn
  have hdF := F.smooth.continuousOn_fderiv_of_isOpen F.change.open_source (by simp)
  have hGq : ContinuousOn (fun y => originalFullCoverMetric S q (F.change y)) F.change.source :=
    (originalFullCoverMetric_smooth S hS q).continuous.comp_continuousOn hF
  have hl : ContinuousOn (fun y => originalFullCoverMetric S q (F.change y)
      (fderiv ℝ F.change y u) (fderiv ℝ F.change y v)) F.change.source :=
    (hGq.clm_apply (hdF.clm_apply continuousOn_const)).clm_apply
      (hdF.clm_apply continuousOn_const)
  have hr : ContinuousOn (fun y => originalFullCoverMetric S p y u v) F.change.source :=
    ((originalFullCoverMetric_smooth S hS p).continuous.continuousOn.clm_apply
      continuousOn_const).clm_apply continuousOn_const
  exact originalOverlapSource_eqOn_of_offAxis S.bundle (S.atlas.charts p) (S.atlas.charts q)
    F hl hr (fun y hy => originalFullCoverMetric_transition_offAxis S hS p q F
      ⟨y, hy.2⟩ hy.1 u v) hx

theorem originalFullCoverMetric_transition_within (hS : S.GeometryConditions)
    (p q : Completion.Surface d)
    (F : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts p) (S.atlas.charts q))
    (x : Model 4) (hx : x ∈ F.change.source) (u v : Model 4) :
    originalFullCoverMetric S q (F.change x)
      (fderivWithin ℝ F.change F.change.source x u)
      (fderivWithin ℝ F.change F.change.source x v) =
      originalFullCoverMetric S p x u v := by
  rw [fderivWithin_of_isOpen F.change.open_source hx]
  exact originalFullCoverMetric_transition S hS p q F x hx u v

theorem originalFullCoverMetric_deck_offAxis (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : ℤ)
    (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts p).chart)
    (u v : Model 4) :
    originalFullCoverMetric S p (ASDAdjoint.deckCoordinates nu k z.val)
      (originalDeckLinearMap nu k u) (originalDeckLinearMap nu k v) =
      originalFullCoverMetric S p z.val u v := by
  have hu := originalDeck_coverTangent S.bundle (S.atlas.charts p) k z
    (originalDeckPoint S p k z) rfl u
  have hv := originalDeck_coverTangent S.bundle (S.atlas.charts p) k z
    (originalDeckPoint S p k z) rfl v
  have ht := originalPhysicalMetric_transport S (originalDeckPoint_base S p k z).symm
    (ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z u)
    (ASDAdjoint.coverTangent nu (S.atlas.charts p).chart z v)
  dsimp only at hu hv
  rw [hu, hv] at ht
  exact ((originalFullCoverMetric_eq_original S hS p (originalDeckPoint S p k z)
    (originalDeckLinearMap nu k u) (originalDeckLinearMap nu k v)).trans ht).trans
      (originalFullCoverMetric_eq_original S hS p z u v).symm

theorem originalFullCoverMetric_deck (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : ℤ)
    (x : Model 4) (hx : x ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart)
    (u v : Model 4) :
    originalFullCoverMetric S p (ASDAdjoint.deckCoordinates nu k x)
      (originalDeckLinearMap nu k u) (originalDeckLinearMap nu k v) =
      originalFullCoverMetric S p x u v := by
  have hG := (originalFullCoverMetric_smooth S hS p).continuous
  have hl : ContinuousOn (fun y => originalFullCoverMetric S p (ASDAdjoint.deckCoordinates nu k y)
      (originalDeckLinearMap nu k u) (originalDeckLinearMap nu k v))
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart) :=
    (((hG.comp (originalDeckLinearMap nu k).continuous).continuousOn.clm_apply
      continuousOn_const).clm_apply continuousOn_const)
  have hr : ContinuousOn (fun y => originalFullCoverMetric S p y u v)
      (ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts p).chart) :=
    (hG.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const
  exact originalFullSource_eqOn_of_offAxis S.bundle (S.atlas.charts p) hl hr
    (fun y hy => originalFullCoverMetric_deck_offAxis S hS p k ⟨y, hy⟩ u v) hx

#print axioms originalPhysicalMetric_transport
#print axioms originalFullCoverMetric_transition_offAxis
#print axioms originalFullCoverMetric_transition
#print axioms originalFullCoverMetric_transition_within
#print axioms originalFullCoverMetric_deck_offAxis
#print axioms originalFullCoverMetric_deck

end KnotHolonomy.P002I02
