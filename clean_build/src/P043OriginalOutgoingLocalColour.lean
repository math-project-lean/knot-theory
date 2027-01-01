import P043OriginalOutgoingCylinderTensor

/-! Smoothness of the literal outgoing canonical coefficient frame
along any actual smooth regular end parameter. Both directions use the
same original physical frame; inversion introduces no extra premise. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingLocalColour
open Geometry.GG41Product
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG22 Geometry.GG24 Geometry.GG26CanonicalFibre Geometry.GG41Original
open P037OriginalProduct P037OriginalFlat P026Ordinary
open P043OriginalOutgoingCylinderTensor
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : AbelianBoundary S) (pos : ASDNormalConventions.PositiveNormalConvention S)
  (anchor : Circle)
local notation "Y" => OutgoingBoundary x d n
local instance : ChartedSpace BoundaryCoord Y := outgoingBoundaryChartedSpace x d n (NeZero.pos n)
local instance : IsManifold 𝓘(ℝ,BoundaryCoord) ∞ Y := outgoingBoundary_smoothAtlas x d n (NeZero.pos n)
local notation "J" => 𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)
local notation "V0" => InitialFibre x d S hS hAb anchor
local instance : NormedAddCommGroup V0 := P043InitialFibreInstances.normed x d S hS hAb anchor
local instance : InnerProductSpace ℝ V0 := P043InitialFibreInstances.inner x d S hS hAb anchor
variable (F : Model 4→active x d n) (U : Set (Model 4)) (hU : IsOpen U)
  (hF : ContMDiffOn (𝓡 4) (𝓘(ℝ,BoundaryCoord).prod 𝓘(ℝ,ℝ)) ∞ F U)

def inverseField (z : Model 4) : AdjointModel→L[ℝ]V0 :=
  inverseColour x d n S hS hAb anchor (F z)

def endField (z : Model 4) : V0→L[ℝ]AdjointModel :=
  (endFrame x d n S hS hAb anchor (F z)).toContinuousLinearEquiv.toContinuousLinearMap

include pos hU hF in
theorem endField_smooth : ContDiffOn ℝ ∞ (endField x d n S hS hAb anchor F) U := by
  let Lb := fun z=>boundaryCover x d n (F z)
  have hLc : ContinuousOn Lb U :=
    (outgoingRegularBoundaryEquiv_symm_continuous x d n).comp_continuousOn
      (((parameter_smooth x d n).comp_contMDiffOn hF).continuousOn.fst)
  have hbase : ContMDiffOn (𝓡 4) (𝓡 3) ∞
      (fun z=>actualBoundaryCoverProjection x d n (Lb z)) U := by
    have he : (fun z=>actualBoundaryCoverProjection x d n (Lb z))=
        (fun z=>(outgoingPhysicalParameter x d n (parameter x d n (F z))).1) := by
      funext z
      apply Subtype.ext
      exact P043OriginalOutgoingEndPosting.native_boundary_read x d n (parameter x d n (F z)).1
    rw [he]
    intro z hz
    exact (((outgoingPhysicalParameter_smooth x d n (NeZero.pos n)).comp_contMDiffOn
      ((parameter_smooth x d n).comp_contMDiffOn hF)) z hz).fst
  have hc : ContDiffOn ℝ ∞
      (fun z=>(actualChosenCoverModelFrame x d S hAb (Lb z)).toContinuousLinearEquiv.toContinuousLinearMap)
      U := by
    apply contDiffOn_clm_apply.mpr
    intro v z hz
    exact (actualChosenCoverModelFrame_comp_smoothAt x d S hS hAb pos anchor
      (P026OriginalContext.originalD20 x d n S anchor) Lb z
      (hLc.continuousAt (hU.mem_nhds hz))
      (hbase.contMDiffAt (hU.mem_nhds hz)) v).contDiffWithinAt
  have hcomp := hc.clm_comp
    (f:=fun _ : Model 4=>(endConstant x d n S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap)
    contDiffOn_const
  exact hcomp

include pos hU hF in
theorem inverseField_smooth : ContDiffOn ℝ ∞ (inverseField x d n S hS hAb anchor F) U := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  have hf := endField_smooth x d n S hS hAb pos anchor F U hU hF
  have hi : ContDiffOn ℝ ∞ (fun z=>(endField x d n S hS hAb anchor F z).inverse) U := by
    intro z hz
    have hinv : (endField x d n S hS hAb anchor F z).IsInvertible :=
      ⟨(endFrame x d n S hS hAb anchor (F z)).toContinuousLinearEquiv,rfl⟩
    exact hinv.contDiffAt_map_inverse.comp_contDiffWithinAt z (hf z hz)
  have hp : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (point x d n S ∘ F) U :=
    (point_smooth x d n S).comp_contMDiffOn hF
  have hg : ContDiffOn ℝ ∞
      (fun z=>(actualGlobalToEndFrame S.bundle true (point x d n S (F z))).toContinuousLinearEquiv.toContinuousLinearMap)
      U := by
    intro z hz
    exact ((actualGlobalToEndFrame_smoothAt S.bundle S.adjoint true
      (point x d n S (F z)) (point_mem x d n S (F z))).comp z
        (hp.contMDiffAt (hU.mem_nhds hz))).contDiffAt.contDiffWithinAt
  have he : inverseField x d n S hS hAb anchor F=
      (fun z=>(endField x d n S hS hAb anchor F z).inverse.comp
        (actualGlobalToEndFrame S.bundle true (point x d n S (F z))).toContinuousLinearEquiv.toContinuousLinearMap) := by
    funext z
    rw [inverseField,inverseColour_end,endField,ContinuousLinearMap.inverse_equiv]
    rfl
  rw [he]
  exact hi.clm_comp hg

def field (z : Model 4) : V0→L[ℝ]AdjointModel :=
  (inverseField x d n S hS hAb anchor F z).inverse

theorem field_read (z : Model 4) (v : V0) :
    field x d n S hS hAb anchor F z v=
      (actualOriginalFrame S.bundle (point x d n S (F z))).symm
        (physicalFrame x d n S hS hAb anchor (F z) v) := by
  rw [field,inverseField,inverseColour,ContinuousLinearMap.inverse_equiv]
  rfl

include pos hU hF in
theorem field_smooth : ContDiffOn ℝ ∞ (field x d n S hS hAb anchor F) U := by
  have hi := inverseField_smooth x d n S hS hAb pos anchor F U hU hF
  intro z hz
  have hinv : (inverseField x d n S hS hAb anchor F z).IsInvertible :=
    ⟨((actualOriginalFrame S.bundle (point x d n S (F z))).trans
      (physicalFrame x d n S hS hAb anchor (F z)).symm).toContinuousLinearEquiv,rfl⟩
  exact hinv.contDiffAt_map_inverse.comp_contDiffWithinAt z (hi z hz)

#print axioms field_smooth
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OriginalOutgoingLocalColour
