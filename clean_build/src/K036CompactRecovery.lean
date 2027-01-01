import K036CompactSourceExt
set_option linter.unusedSectionVars false

set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

section K036ReusedSlice1

/-! Original helper P043RotationCompactDiagonal; exact post-import bytes follow. -/
section SourceAssemblyPart3

/-! The actual compact diagonal of R Rinv. Each inverse factory reads as
the original fC or gC times the same full selected field. Full-arrow
transport and the actual cutoff circle identity close the whole core. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactDiagonal
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG26CanonicalFibre GG28Construction
open P037SameWitness P037PairedNative P037OriginalSourceSections
open KnotHolonomy.P002I02 KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) [NeZero n]
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
  (w : Paired x d n S hn anchor) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
  (D26 : GG26Data x d S hS hAb anchor)
attribute [local instance] compactSlotTopology
local notation "D" => P026Original.ofOriginal x d n S hS hAb pos anchor hn w.Q hR
local notation "Core" => P043RotationSelectedCore.Core x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29
local notation "full" s => P043RotationSelectedSource.fullSection x d n S hS hAb anchor hn w.Q.D7 (D).D28 (D).D29 s
local notation "data" s => P043RotationCompactToOriginal.fullData x d n S hS hAb anchor hn w pos hR s
local notation "f" => P043RotationPhysicalCutoff.fC x d n S hn anchor w.B
local notation "g" => P043RotationPhysicalCutoff.gC x d n S hn anchor w.B
local notation "proj" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).projection
local notation "dom" i => (normalized809Family x d n S hn w.Q.D7.charts.beta i).domain
variable (R1 : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 1)

private theorem compactWeightedEvaluation (r s : ℝ) (T : E4 →L[ℝ] AdjointModel)
    (v : E4) (h : r^2+s^2=1) :
    (r • (r • T)) v+(s • (s • T)) v=T v := by
  simp only [smul_apply]
  calc
    _ = (r^2) • T v+(s^2) • T v := by
      exact congrArg₂ (fun p q : AdjointModel => p+q)
        ((mul_smul r r (T v)).symm.trans (congrArg (fun c : ℝ => c • T v) (pow_two r).symm))
        ((mul_smul s s (T v)).symm.trans (congrArg (fun c : ℝ => c • T v) (pow_two s).symm))
    _ = (r^2+s^2) • T v := (add_smul (r^2) (s^2) (T v)).symm
    _ = T v := (congrArg (fun c : ℝ => c • T v) h).trans (one_smul ℝ (T v))


theorem compact_recovery
    (s c : Core)
    (left right : Normalized809Index x d n S → E4 → E4 →L[ℝ] AdjointModel)
    (hfull : ∀ (i : w.Q.D7.native.Chart) (z : E4), z∈w.Q.D7.native.domain i → ∀ v : Fin 1 → E4,
      selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i (c.val i z v) =
        left (w.Q.D7.charts.finite.index i) z (v 0) + right (w.Q.D7.charts.finite.index i) z (v 0))
    (hl : ∀ (i : Normalized809Index x d n S) (z : E4), z∈(dom i) →
      left i z = f ((proj i) z) • f ((proj i) z) • (full s).one i z)
    (hr : ∀ (i : Normalized809Index x d n S) (z : E4), z∈(dom i) →
      right i z = g ((proj i) z) • g ((proj i) z) • (full s).one i z) : c = s := by
  refine selected_source_ext x d n S hS hAb anchor hn w pos hR c s ?_
  intro i z hz v
  let receiver := w.Q.D7.charts.finite.index i
  let point := (proj receiver) z
  have hRead := hfull i z hz v
  have hOriginal := DFunLike.congr_fun (hl receiver z hz) (v 0)
  have hCaps := DFunLike.congr_fun (hr receiver z hz) (v 0)
  have hSum := congrArg₂ (fun p q : AdjointModel => p+q) hOriginal hCaps
  have hWeights := compactWeightedEvaluation (f point) (g point) ((full s).one receiver z) (v 0)
    (P043RotationPhysicalCutoff.compact_circle x d n S hn anchor w.B point)
  have hSelected := full_selected_read x d n S hS hAb anchor hn w pos hR s i z hz (v 0)
  have hv : (fun _ : Fin 1=>v 0)=v := by
    funext k
    exact congrArg v (Subsingleton.elim 0 k)
  have hSlots := congrArg (fun slots : Fin 1→E4 =>
    selectedCoordinates x d n S hS hAb anchor hn w.Q.D7 i (s.val i z slots)) hv
  p053_kernel_application (hRead.trans (hSum.trans (hWeights.trans (hSelected.trans hSlots)))) []

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationCompactDiagonal

end
end SourceAssemblyPart3
end K036ReusedSlice1
