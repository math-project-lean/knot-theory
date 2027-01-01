import P026FullArrow
import P026AtlasDerivatives

/-! Every genuine smooth original full-family arrow between selected
charts is an actual positive native arrow. The positivity is derived from
the preserved local deck classification and the original GG07 laws. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationFullNativeArrow
open Geometry.GG02.NormalizedFamily809
open P026FullBundle P026GG28AtlasLocality P026GG28ArrowLocality GG29Construction
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (D7 : GG07Data x d n S hn) (i j : D7.native.Chart)
  (A : Arrow x d n S hn D7.charts.beta (D7.charts.finite.index i) (D7.charts.finite.index j))

theorem positive (z : E4) (hz : z∈A.base.source) : 0<(fderiv ℝ A.base z).det := by
  obtain ⟨a,hai,haj,haz,ha⟩ := D7.laws.lift_complete i j z (A.base z)
    (A.source hz) (A.target (A.base.map_source hz)) (A.projection z hz).symm
  let b := selectedArrow x d n S hn D7 a (D7.charts.finite.index i)
    (D7.charts.finite.index j) (congrArg D7.charts.finite.index hai)
    (congrArg D7.charts.finite.index haj)
  have hb : z∈b.base.source := haz
  have hbpos : 0<(fderiv ℝ b.base z).det := a.orientation z haz
  obtain ⟨k,hnear⟩ := maps_locally_target_deck
    (normalized809Family x d n S hn D7.charts.beta (D7.charts.finite.index j))
    A.base b.base A.smooth b.smooth_inverse A.target b.target
    (fun y hy hy'=> (A.projection y hy).trans (b.projection y hy').symm)
    (normalized_has_local_deck_lifts x d n S hn D7.charts.beta (D7.charts.finite.index j))
    z hz hb
  have hbt : b.base z∈D7.native.domain j := b.target (b.base.map_source hb)
  have hd : DifferentiableAt ℝ (D7.native.deck j k) (b.base z) :=
    deck_differentiableAt D7.native j k (b.base z) hbt
  have hb' : DifferentiableAt ℝ b.base z :=
    (b.smooth.contDiffAt (b.base.open_source.mem_nhds hb)).differentiableAt (by simp)
  have hdk : 0<(fderiv ℝ (D7.native.deck j k) (b.base z)).det := by
    rw [←deckDerivative_eq_fderiv D7.native j k (b.base z) hbt]
    exact D7.laws.deck_orientation j k (b.base z) hbt
  change (A.base : E4→ E4)=ᶠ[𝓝 z] ((D7.native.deck j k) ∘ b.base) at hnear
  rw [hnear.fderiv_eq,fderiv_comp z hd hb']
  change 0<LinearMap.det
    ((fderiv ℝ (D7.native.deck j k) (b.base z)).toLinearMap.comp (fderiv ℝ b.base z).toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos hdk hbpos

def nativeArrow : D7.native.Arrow where
  sourceChart := i
  targetChart := j
  map := A.base
  source_subset := A.source
  target_subset := A.target
  smooth := A.smooth
  smooth_inverse := A.smooth_inverse
  projection_eq := A.projection
  orientation := positive x d n S hn D7 i j A

theorem nativeArrow_map : (nativeArrow x d n S hn D7 i j A).map=A.base := rfl

theorem selectedArrow_native :
    selectedArrow x d n S hn D7 (nativeArrow x d n S hn D7 i j A)
      (D7.charts.finite.index i) (D7.charts.finite.index j) rfl rfl=A := by
  cases A
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationFullNativeArrow
