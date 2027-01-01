import P043RotationPhysicalCutoff

/-! Actual plateau neighborhoods and all positive-order native jets of
the same original theta rotation. A physical pointmap pulls the proven
plateau germ; it does not supply a new scalar cutoff or jet hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPhysicalCutoff
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualCapAttachment
open GG39bOriginalNative GG39bOriginalTails GG39bOriginalNativeProduct GG39bOriginalEnds
open Geometry.GG41Original Geometry.GG41Product
universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem compact_lower_germ (p : ActualTwoCapAttachment x d S.completion)
    (hp : p∈closedCore x d n S (sameBandLevels x d n S hn anchor B)) :
    fC x d n S hn anchor B =ᶠ[𝓝 p] (fun _=>1) ∧
      gC x d n S hn anchor B =ᶠ[𝓝 p] (fun _=>0) := by
  have h := (thetaCutoff x d n S hn B.D (sameBandLevels x d n S hn anchor B)).one_nhds.filter_mono
    (nhds_le_nhdsSet hp)
  constructor
  · filter_upwards [h] with y hy
    change entryF ((thetaCutoff x d n S hn B.D _).scalar y)=1
    rw [hy,entryF_one]
  · filter_upwards [h] with y hy
    change entryG ((thetaCutoff x d n S hn B.D _).scalar y)=0
    rw [hy,entryG_one]

theorem compact_upper_germ (p : ActualTwoCapAttachment x d S.completion)
    (hp : p∉openCore x d n S (sameBandLevels x d n S hn anchor B)) :
    fC x d n S hn anchor B =ᶠ[𝓝 p] (fun _=>0) ∧
      gC x d n S hn anchor B =ᶠ[𝓝 p] (fun _=>1) := by
  have hs : p∉tsupport (thetaC x d n S hn anchor B) := fun h=>
    hp ((thetaCutoff x d n S hn B.D (sameBandLevels x d n S hn anchor B)).support h)
  have he : thetaC x d n S hn anchor B =ᶠ[𝓝 p] (fun _=>0) :=
    notMem_tsupport_iff_eventuallyEq.mp hs
  constructor
  · filter_upwards [he] with y hy
    change entryF (thetaC x d n S hn anchor B y)=0
    rw [hy,entryF_zero]
  · filter_upwards [he] with y hy
    change entryG (thetaC x d n S hn anchor B y)=1
    rw [hy,entryG_zero]

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (c : E→ActualTwoCapAttachment x d S.completion) (z : E) (hc : ContinuousAt c z)

include hc in
theorem compact_lower_jets
    (hp : c z∈closedCore x d n S (sameBandLevels x d n S hn anchor B)) (q : ℕ) :
    iteratedFDeriv ℝ (q+1) (fC x d n S hn anchor B ∘ c) z=0 ∧
      iteratedFDeriv ℝ (q+1) (gC x d n S hn anchor B ∘ c) z=0 := by
  have h := compact_lower_germ x d n S hn anchor B (c z) hp
  have hf := ((h.1.comp_tendsto hc).iteratedFDeriv ℝ (q+1)).eq_of_nhds
  have hg := ((h.2.comp_tendsto hc).iteratedFDeriv ℝ (q+1)).eq_of_nhds
  simpa only [Function.comp_def,iteratedFDeriv_succ_const,Pi.zero_apply] using And.intro hf hg

include hc in
theorem compact_upper_jets
    (hp : c z∉openCore x d n S (sameBandLevels x d n S hn anchor B)) (q : ℕ) :
    iteratedFDeriv ℝ (q+1) (fC x d n S hn anchor B ∘ c) z=0 ∧
      iteratedFDeriv ℝ (q+1) (gC x d n S hn anchor B ∘ c) z=0 := by
  have h := compact_upper_germ x d n S hn anchor B (c z) hp
  have hf := ((h.1.comp_tendsto hc).iteratedFDeriv ℝ (q+1)).eq_of_nhds
  have hg := ((h.2.comp_tendsto hc).iteratedFDeriv ℝ (q+1)).eq_of_nhds
  simpa only [Function.comp_def,iteratedFDeriv_succ_const,Pi.zero_apply] using And.intro hf hg

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationPhysicalCutoff
