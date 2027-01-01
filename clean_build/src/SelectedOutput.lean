import FrameTransfer
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1030000
set_option maxRecDepth 9600
open Set Function Filter Topology
open scoped ContDiff
namespace Knot036.SelectedOutput
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open Geometry.GG02.NormalizedFamily809 GG28Construction
open P026FullBundle P026FullFamilyGroupoid P026SelectedFamilyBundle
open P037OriginalSourceSections
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
  (hS : S.GeometryConditions) (hAb : EndpointIndexContracts.AbelianBoundary S)
  (anchor : Circle) (hn : 0<n) (D7 : GG07Data x d n S hn)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (D28 : GG28Data x d n S hS hAb anchor hn D7)
  (D29 : GG29Data x d n S hS hAb anchor hn D7 D28)
local notation "F" => selectedFibre x d n S hS hAb anchor hn D7
local notation "e" => selectedCoordinates x d n S hS hAb anchor hn D7
local notation "R" => D29.tensor.ordered
local notation "Ra" => D29.tensor.alternating 2
local notation "O[" q "]" => NativeCompactCore.Core D7.native
  (fun i => NativeOrdered 4 q (F i)) ((R) q).toNativeLinearTransport


theorem ordered_naturality (q : ℕ) (s : O[q]) (i j : D7.native.Chart)
    (A : Arrow x d n S hn D7.charts.beta (D7.charts.finite.index i) (D7.charts.finite.index j))
    (z : E4) (hz : z ∈ A.base.source) (v : Fin q → E4) :
    e j (s.val j (A.base z) (fun l => fderiv ℝ A.base z (v l))) =
      D29.ordinary.family.E A z (e i (s.val i z v)) := by
  let a := P043RotationFullNativeArrow.nativeArrow x d n S hn D7 i j A
  have ha : z ∈ D7.native.arrowDomain a := hz
  have h := congrArg (fun U => U (fun l : Fin q => D7.native.derivative a z (v l)))
    ((NativeCompactCore.core_compatible s).2 a z ha)
  have ho := ((R) q).overlap_apply a z ha (s.val (D7.native.sourceChart a) z)
    (fun l => D7.native.derivative a z (v l))
  have h' := h.trans ho
  have hv : (fun l : Fin q => (D7.native.derivative a z).symm (D7.native.derivative a z (v l))) =
      v := by funext k; exact ContinuousLinearEquiv.symm_apply_apply _ _
  rw [hv] at h'
  have hh := congrArg (e j) h'
  erw [P043RotationSelectedCore.coefficient_read x d n S hS hAb anchor hn D7 D28 D29 a z] at hh
  have hh' : e j (s.val j (A.base z) (fun l : Fin q => D7.native.derivative a z (v l))) =
      D29.ordinary.family.E A z (e i (s.val i z v)) :=
    hh.trans (congrArg (fun t : Arrow x d n S hn D7.charts.beta (D7.charts.finite.index i)
      (D7.charts.finite.index j) => D29.ordinary.family.E t z (e i (s.val i z v)))
      (P043RotationFullNativeArrow.selectedArrow_native x d n S hn D7 i j A))
  have hd := GG29Construction.arrowDerivative_eq_fderiv D7.native a z ha
  have hs : (fun l : Fin q => D7.native.derivative a z (v l)) = (fun l => fderiv ℝ A.base z (v l)) := by
    funext k
    exact congrArg (fun L : E4 →L[ℝ] E4 => L (v k)) hd
  exact (congrArg (fun vv : Fin q → E4 => e j (s.val j (A.base z) vv)) hs).symm.trans hh'

variable (H : NativeHodgeTwoData D7.native (selectedFibre x d n S hS hAb anchor hn D7))
   (s : ActualNativeCores.Target D7.native (selectedFibre x d n S hS hAb anchor hn D7)
     D28.native (D29.tensor.alternating 2) H (D29.tensor.ordered 0))

def value0 (i : D7.native.Chart) (z : E4) : AdjointModel :=
  e i (s.1.val i z Fin.elim0)

def value2 (i : D7.native.Chart) (z : E4) : NativeAlternating 4 2 AdjointModel :=
  (e i).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousAlternatingMap (s.2.val.val i z)

theorem smooth0 (i : D7.native.Chart) :
    ContDiffOn ℝ ∞ (value0 x d n S hS hAb anchor hn D7 D28 D29 H s i) (D7.native.domain i) := by
  have h := (e i).toContinuousLinearEquiv.contDiff.comp_contDiffOn
    ((continuousMultilinearCurryFin0 ℝ E4 (F i)).contDiff.comp_contDiffOn
      (NativeCompactCore.core_smooth s.1 i))
  apply h.congr
  intro z _
  exact congrArg (fun v : Fin 0 → E4 => e i (s.1.val i z v)) (Subsingleton.elim _ 0)

theorem smooth2 (i : D7.native.Chart) :
    ContDiffOn ℝ ∞ (value2 x d n S hS hAb anchor hn D7 D28 D29 H s i) (D7.native.domain i) := by
  let f : NativeOrdered 4 2 (F i) →L[ℝ] NativeOrdered 4 2 AdjointModel :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin 2 => E4)
      (F i) AdjointModel (e i).toContinuousLinearEquiv.toContinuousLinearMap
  let p := P043AlternatingTwoProjection.continuousLinear (E := E4) (V := AdjointModel)
  let v := NativeTargetJets.alternatingCoreToOrdered (Ra) ((R) 2) s.2.val
  apply (p.contDiff.comp_contDiffOn (f.contDiff.comp_contDiffOn (NativeCompactCore.core_smooth v i))).congr
  intro z _
  exact (P043AlternatingTwoProjection.project_alternating (value2 x d n S hS hAb anchor hn D7 D28 D29 H s i z)).symm

def sectionOut : SourceSection x d n S hn D7.charts.beta D29.ordinary.family
    D7.native.Chart D7.charts.finite.index := by
  refine SourceSectionShape.mk (value0 x d n S hS hAb anchor hn D7 D28 D29 H s) (fun _ _ => 0) (value2 x d n S hS hAb anchor hn D7 D28 D29 H s) ?_ ?_ ?_
  ·
    intro i j A z hz
    have h := ordered_naturality x d n S hS hAb anchor hn D7 D28 D29 0 s.1 i j A z hz Fin.elim0
    have hv : (fun l : Fin 0 => fderiv ℝ A.base z (Fin.elim0 l)) = Fin.elim0 := Subsingleton.elim _ _
    rw [hv] at h
    exact h
  · intro i j A z hz v; exact (map_zero _).symm
  · intro i j A z hz v
    exact ordered_naturality x d n S hS hAb anchor hn D7 D28 D29 2 (NativeTargetJets.alternatingCoreToOrdered (Ra) ((R) 2) s.2.val)
      i j A z hz v

#print axioms ordered_naturality
#print axioms smooth0
#print axioms smooth2
#print axioms sectionOut
end Knot036.SelectedOutput
end
