import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25SignedSmoothOutgoingClutch
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25AxialInverseGerms
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG17 GG20 GG22 GG24 GG01 GG13CoverNative
universe u


open GG13 GG14
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (p₁ p₂ : Completion.Surface d.disk)
local notation "N" => normalUniformizingCoordinates n
set_option quotPrecheck false
local notation "C₁" => (S.atlas.charts p₁).chart
local notation "C₂" => (S.atlas.charts p₂).chart
local notation "F₁" => uniformizingMap S.completion n C₁
local notation "F₂" => uniformizingMap S.completion n C₂

open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
local notation "m(" p ")" => actualCoverMetricTensor n (S.metricData.surfaceMetrics p) (S.metricData.normalConnections p)
open MeasureTheory
theorem physical_composed_posting (p₃ : Completion.Surface d.disk) {a b : axisPlane} {r s : ℝ} (hr : 0<r) (hs : 0<s)
    (f : C(axisBox a r,Model 4)) (g : C(axisBox b s,Model 4))
    (pf : axisBoxPosting x d S p₁ p₂ f) (pg : axisBoxPosting x d S p₂ p₃ g)
    (hb : b.val∈actualStrictTail S p₂) (hq : F₁ a.val=F₂ b.val) :
    ∃ ε>0, ∃ h : C(axisBox a ε,Model 4), axisBoxPosting x d S p₁ p₃ h ∧
      ∀ t, boxFits a ε t → boxFits a r t ∧ boxFits b s (boxTotal f t) ∧ boxTotal h t=boxTotal g (boxTotal f t) := by
  have center := pf (boxCenter a hr)
  have eq : f (boxCenter a hr)=b.val :=
    actualStrictTail_axis_fibre_unique x d S p₂ _ _ center.2.1 hb (center.2.2.2.mpr rfl) b.property
      (center.2.2.1.trans (by rwa [boxPost_center]))
  obtain ⟨ε,hε,le,fit⟩ := exists_box_shrink hr hs f eq
  let F := f.comp (⟨boxIncl le,boxIncl_cont le⟩ : C(axisBox a ε,axisBox a r))
  let H := fun q : axisBox a ε => boxRestrict (F q) (fit q)
  let h := g.comp (⟨H,boxRestrict_cont F fit⟩ : C(axisBox a ε,axisBox b s))
  have same (q : axisBox a ε) : boxPost (H q)=F q := boxPost_restrict _ _
  refine ⟨ε,hε,h,?_,?_⟩
  · intro q; have u := pf (boxIncl le q); have v := pg (H q)
    refine ⟨u.1,v.2.1,v.2.2.1.trans ((congrArg F₂ (same q)).trans u.2.2.1),?_⟩
    exact v.2.2.2.trans u.2.2.2
  · intro t ht
    let q := boxRestrict t ht
    have hr' := boxFits_mono le ht
    have old : boxRestrict t hr'=boxIncl le q := boxPost_injective ((boxPost_restrict _ _).trans (boxPost_restrict t ht).symm)
    have ff : boxTotal f t=F q := by rw [boxTotal_on f t hr',old]; rfl
    refine ⟨hr',ff ▸ fit q,?_⟩
    rw [ff,boxTotal_on h t ht,boxTotal_on g (F q) (fit q)]; rfl
#print axioms physical_composed_posting
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
