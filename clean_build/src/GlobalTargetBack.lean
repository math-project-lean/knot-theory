import KnotHolonomy.ContractRevision20261029.NativeCurvatureTraceFourForm
import KnotHolonomy.ContractRevision20261029.NativeNormalTopFormPullback
import KnotHolonomy.ContractRevision20261030.ActualRegularOriginalHighFredholm
import ColumnDiagonal
import CurvatureSums
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Function.Basic
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.A12
import Lean.Elab.BuiltinCommand
import Lean.Elab.Term
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.Map
import P043OriginalProductCores
import P053FirstJetCoercivity
import P053IncomingAdjointReadback
import P053N12OriginalActualChannels
import P053N12OriginalNativeCompleteness
import P053OutgoingAdjointReadback
import P037IncomingSourceOrientation
import P037OriginalCalibratedCopyData
import P037OutgoingSourceOrientation
import P053IncomingBallChartMeasure
import P053IncomingCylinderOrientation
import P053N12CompactWeightSameQReadbacks
import P053N12OriginalActualWeightMatching
import P053ProductCoefficientReadback
import P053RefinedHodgeDescent
import P053TailChartMeasure
import OriginalProductInstances
import P053E29OriginalLocalCore
import P053E29OriginalRestrictedCore
import P053N12OriginalChannelDifferential
import P053OrientedChartMeasure
import P053RefinedCoarseSquare
import P053RefinedSignedCore
import RotationIndex
import K036ForwardSource
import P043RotationWholeTargetMapsTail
import GlobalOrderedBack
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff
namespace Knot036.Back.Global
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P043CoreCapCylinderGlobalTarget Knot036.Atlas P043AlternatingTwoProjection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037Hodge P037BandFields
open P043RotationNativeCoordinates P043CoreCapCylinderAlternatingTransport
universe u v w r

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  (D26 : GG26Data x d S hS hAb anchor)
  {M : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) {ι : Type v}
  (C0 : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (cal : P037OrientedGeometry.CalibrationData I C0)
  (covers0 : ∀p : M,∃i,p∈(C0 i).source)
  (g0 : NativeMetricData (ofDiffeomorphicCover I C0 covers0))
  (L : Diffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (hsign : ∀i (p : (C0 i).source),cal.sign i p=P037GlobalCalibration.sourceSign I C0 L i p)
local notation "C" => P037OrientedGeometry.charts I C0 cal
local notation "cv" => P037OrientedGeometry.charts_cover I C0 cal covers0
local notation "g" => P037OrientedGeometry.metric I C0 cal covers0 g0
local notation "A" => ofDiffeomorphicCover I C cv
variable (base : ZMod n→Diffeomorph I I M M ∞)
  {X : Type} [TopologicalSpace X] (D : P043RotationQuotientAtlas.LinearCover X 4 n)
  (hconj : ∀k z,L.symm (D.deck k z)=base k (L.symm z))
local notation "Aq" => P043RotationQuotientAtlas.atlas D
local notation "V" => InitialFibre x d S hS hAb anchor
local notation "V0" => nativeFibres x d S hS hAb anchor A
local notation "Vq" => nativeFibres x d S hS hAb anchor Aq
local notation "B0" => nativeCoefficients x d S hS hAb anchor A
local notation "Bq" => P043QuotientCoefficients.adjoint x d S hS hAb anchor D26 D
local notation "Ro0" => nativeOrdered x d S hS hAb anchor A
local notation "Roq" => P043QuotientCoefficients.ordered x d S hS hAb anchor D26 D
local notation "Ra0" => nativeAlternating x d S hS hAb anchor A 2
local notation "Raq" => P043QuotientCoefficients.alternating x d S hS hAb anchor D26 D 2
local notation "QC" q => P043RotationQuotientAtlas.OrderedCore D V Bq (Roq q)
local notation "OC" q => OrderedCore x d S hS hAb anchor I C cv q
local notation "R" => localToGlobal I C L

variable (gq : NativeMetricData (P043RotationQuotientAtlas.atlas D))
  (hmetric : ∀z v w,gq.tensor () z v w=P043PartialMetricRechart.tensor I C0 covers0 g0 L.toPartialDiffeomorph z v w)
local notation "H0" => P039ActualCapHodge.nativeData x d S hS hAb anchor A g nativeBasis
local notation "Hq" => P039ActualCapHodge.nativeData x d S hS hAb anchor Aq gq nativeBasis
local notation "TC" => ActualNativeCores.Target A V0 B0 Ra0 H0 (Ro0 0)
local notation "TCq" => ActualNativeCores.Target Aq Vq Bq Raq Hq (Roq 0)


local notation "os" => OrderedSigned x d S hS hAb anchor D26 I C cv base
local notation "readQ" => ordered x d S hS hAb anchor D26 I C0 cal covers0 L D
local notation "altq" => P043RotationAlternatingCore.core Aq Vq Bq (Roq 2) Raq
local notation "inc" => NativeTargetJets.alternatingCoreToOrdered Ra0 (Ro0 2)
local notation "incq" => NativeTargetJets.alternatingCoreToOrdered Raq (Roq 2)
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1700000

theorem return_isometry {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (gIn gOut : E4 →L[ℝ] E4 →L[ℝ] ℝ) (T : E4 ≃L[ℝ] E4)
    (hT : 0 < T.toLinearMap.det) (hmetric : ∀ v w, gOut (T v) (T w) = gIn v w)
    (α₀ : E4 [⋀^Fin 2]→L[ℝ] W) (hA : calibratedHodge nativeBasis gIn 1 α₀ = α₀) (c : ℝ) :
    calibratedHodge nativeBasis gOut 1 (c • α₀.compContinuousLinearMap T.symm.toContinuousLinearMap) =
      c • α₀.compContinuousLinearMap T.symm.toContinuousLinearMap := by
  have hmul : T.toLinearMap.det * T.symm.toLinearMap.det = 1 := T.toLinearEquiv.det_mul_det_symm
  have hpos : 0 < T.symm.toLinearMap.det :=
    (mul_pos_iff_of_pos_left hT).mp (hmul.symm ▸ (show (0 : ℝ) < 1 from zero_lt_one))
  refine P043CoreCapCylinderPositiveHodge.isometry_selfDual gOut gIn T.symm hpos ?_ α₀ hA c
  intro v w
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using (hmetric (T.symm v) (T.symm w)).symm

#print axioms return_isometry

local notation "DN" => descend x d S hS hAb anchor D26 I C0 cal covers0 L base D hconj

include hsign hmetric in
theorem descended_sd (s : TC) (hs : (os) ((inc) s.2.val)) (y : NativeE 4) :
    ∃ a : NativeAlternating 4 2 V,
      ((DN) ((inc) s.2.val) hs).val () y = a.toContinuousMultilinearMap ∧
      calibratedHodge nativeBasis (gq.tensor () y) 1 a = a := by
  obtain ⟨i,hi⟩ := (cv) (L.symm y)
  let z := (C i) (L.symm y)
  have hz := (C i).map_source hi
  have hy : R i z = y := localToGlobal_globalChart I C L i y ⟨mem_univ _,hi⟩
  let T := P043CoreCapCylinderGlobalPositive.tangent I C0 cal L i z hz
  let a := (s.2.val.val i z).compContinuousLinearMap T.symm.toContinuousLinearMap
  have hm (v w : NativeE 4) : gq.tensor () (R i z) (T v) (T w) = (g).tensor i z v w := by
    rw [hmetric]
    exact P043CoreCapCylinderGlobalPositive.metric I C0 cal covers0 g0 L i z hz v w
  have hv := s.2.property i z hz
  rw [P039ActualCapHodge.nativeData_actual] at hv
  have he := return_isometry
    ((g).tensor i z) (gq.tensor () (R i z)) T
    (P043CoreCapCylinderGlobalPositive.tangent_positive I C0 cal L hsign i z hz)
    hm (s.2.val.val i z) hv 1
  rw [one_smul,hy] at he
  refine ⟨a,?_,he⟩
  apply ContinuousMultilinearMap.ext
  intro v
  have hr := read_at x d S hS hAb anchor D26 I C0 cal covers0 L base D hconj
    ((inc) s.2.val) hs i z hz v
  rw [hy] at hr
  exact hr

include hsign hmetric in
def down (s : TC) (hs0 : (os) s.1) (hs2 : (os) ((inc) s.2.val)) : TCq := by
  refine ⟨(DN) s.1 hs0,⟨(altq) ((DN) ((inc) s.2.val) hs2),?_⟩⟩
  intro i y _
  cases i
  obtain ⟨a,ha,hA⟩ := descended_sd x d S hS hAb anchor D26 I C0 cal covers0 g0 L hsign base D hconj
    gq hmetric s hs2 y
  rw [P039ActualCapHodge.nativeData_actual]
  change calibratedHodge nativeBasis (gq.tensor () y) 1
    (project (((DN) ((inc) s.2.val) hs2).val () y)) = project _
  rw [ha,project_alternating]
  exact hA

local notation "lower" => down x d S hS hAb anchor D26 I C0 cal covers0 g0 L hsign base D hconj gq hmetric

theorem down_ordered (s : TC) (hs0 : (os) s.1) (hs2 : (os) ((inc) s.2.val)) :
    (incq) ((lower) s hs0 hs2).2.val = (DN) ((inc) s.2.val) hs2 := by
  apply NativeCompactCore.ext_on
  intro i y _
  cases i
  obtain ⟨a,ha,_⟩ := descended_sd x d S hS hAb anchor D26 I C0 cal covers0 g0 L hsign base D hconj
    gq hmetric s hs2 y
  change (project (((DN) ((inc) s.2.val) hs2).val () y)).toContinuousMultilinearMap = _
  rw [ha,project_alternating]

theorem down_cancel (s : TC) (hs0 : (os) s.1) (hs2 : (os) ((inc) s.2.val)) :
    runLinear ((readQ) 0) ((lower) s hs0 hs2).1 = s.1 ∧
    runLinear ((readQ) 2) ((incq) ((lower) s hs0 hs2).2.val) = (inc) s.2.val := by
  rw [down_ordered]
  exact ⟨lift_descend x d S hS hAb anchor D26 I C0 cal covers0 L base D hconj _ hs0,
    lift_descend x d S hS hAb anchor D26 I C0 cal covers0 L base D hconj _ hs2⟩

#print axioms descended_sd
#print axioms down
#print axioms down_ordered
#print axioms down_cancel
end Knot036.Back.Global
end