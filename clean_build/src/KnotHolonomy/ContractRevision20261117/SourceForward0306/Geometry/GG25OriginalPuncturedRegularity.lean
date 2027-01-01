import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25ActualInverseGerms
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25NativeTwoSidedInverse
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
def boxTotal {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (y : Model 4) : Model 4 := by
  classical
  exact if h : boxFits a r y then f (boxRestrict y h) else 0

theorem boxTotal_on {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (y : Model 4)
    (hy : boxFits a r y) : boxTotal f y=f (boxRestrict y hy) := by simp [boxTotal,hy]

theorem boxTotal_contAt {a : axisPlane} {r : ℝ} (f : C(axisBox a r,Model 4)) (y : Model 4)
    (hy : boxFits a r y) : ContinuousAt (boxTotal f) y := by
  apply ((boxFits_open a r).continuousOn_iff.mp _ hy)
  rw [continuousOn_iff_continuous_restrict]
  let j : C({z | boxFits a r z},Model 4) := ⟨Subtype.val,continuous_subtype_val⟩
  have hc := boxRestrict_cont j (fun z => z.property)
  exact (f.continuous.comp hc).congr (fun z => (boxTotal_on f z.val z.property).symm)

theorem actualBoxLift_punctured_smooth {a : axisPlane} {r : ℝ} (hn : 0<n)
    (f : C(axisBox a r,Model 4)) (post : axisBoxPosting x d S p₁ p₂ f)
    (z : Model 4) (hz : boxFits a r z) (hoff : normalProjection z ≠ 0) :
    ContDiffAt ℝ ∞ (boxTotal f) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let g := boxTotal f
  have hpost (y : Model 4) (hy : boxFits a r y) :
      y∈actualStrictTail S p₁ ∧ g y∈actualStrictTail S p₂ ∧ F₂ (g y)=F₁ y ∧
      (normalProjection (g y)=0 ↔ normalProjection y=0) := by
    have H := post (boxRestrict y hy)
    rw [boxPost_restrict] at H
    simpa only [g,boxTotal_on f y hy,boxRestrict,boxSplit] using H
  have h := hpost z hz
  have co := boxTotal_contAt f z hz
  obtain ⟨R,_,cs,_,eR⟩ := positiveNativeUniformizing_smoothInverseGerm n hn (g z) (fun e=>hoff (h.2.2.2.mp e))
  let Y := fun y => (C₂).chart.symm (F₁ y)
  have ef (y : Model 4) (hy : boxFits a r y) : Y y=N (g y) := by
    change (C₂).chart.symm (F₁ y)=_
    rw [←(hpost y hy).2.2.1]; exact (C₂).chart.left_inv (hpost y hy).2.1.1
  have htrg : F₁ z∈(C₂).chart.target := h.2.2.1 ▸ (C₂).chart.map_source h.2.1.1
  have cY : ContDiffAt ℝ ∞ Y z := by
    apply contMDiffAt_iff_contDiffAt.mp
    exact ((C₂).smooth_inverse.contMDiffAt ((C₂).chart.open_target.mem_nhds htrg)).comp z
      (((C₁).smooth.contMDiffAt ((C₁).chart.open_source.mem_nhds h.1.1)).comp z
        (normalUniformizingCoordinates_contDiffAt n hoff).contMDiffAt)
  have hcR : ContDiffAt ℝ ∞ R (Y z) := ef z hz ▸ cs
  apply (hcR.comp z cY).congr_of_eventuallyEq
  filter_upwards [(boxFits_open a r).mem_nhds hz,co.tendsto.eventually eR] with y hy ey
  change g y=R (Y y)
  rw [ef y hy]; exact ey.symm
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG25Canonical.actualBoxLift_punctured_smooth
