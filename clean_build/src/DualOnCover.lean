import FrameTransfer
import CalibratedInverse
import AlignedCharts
import RecoverAlternating
import NativePairNorm
import K036SourceInverse
import K036SourceAllOrders
import K036IncomingDeep
import K036IncomingField
import OriginalRestriction
import RetainedPairNorm
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace Knot036.Back.Cover
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P043RotationNativeCoordinates P043AlternatingTwoProjection Knot036.Return
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037Hodge P037BandFields

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M ι : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)

local notation "A" => ofDiffeomorphicCover I C covers
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "Ra" => nativeAlternating x d S hS hAb anchor A 2

variable (L : NativeAtlasLaws (ofDiffeomorphicCover I C covers))
  (g : NativeMetricData (ofDiffeomorphicCover I C covers))

local notation "Ro" => nativeOrdered x d S hS hAb anchor A 2
local notation "alt" => P043RotationAlternatingCore.core A V B Ro Ra
local notation "OC" => OrderedCore x d S hS hAb anchor I C covers 2
local notation "col" => InitialFibre x d S hS hAb anchor
set_option maxHeartbeats 1250000

def standard (s : OC) (i : ι) (z : NativeE 4) : Prop :=
  ∃ a : NativeAlternating 4 2 col, s.val i z = a.toContinuousMultilinearMap ∧
    calibratedHodge nativeBasis (g.tensor i z) 1 a = a

theorem standard_zero (s : OC) (i : ι) (z : NativeE 4) (h : s.val i z = 0) :
    standard x d S hS hAb anchor I C covers g s i z := by
  refine ⟨0,h,?_⟩
  rw [← P039CalibratedHodge.starOperator_actual nativeBasis
      (InitialFibre x d S hS hAb anchor) (g.tensor i z) 0,map_zero]

include L in
theorem standard_on_cover (s : OC)
    (hs : ∀ p, ∃ i, p ∈ (C i).source ∧ standard x d S hS hAb anchor I C covers g s i (C i p))
    (j : ι) (z : NativeE 4) (hz : z ∈ (C j).target) :
    standard x d S hS hAb anchor I C covers g s j z := by
  let t := (alt) s
  have ht : ∀ i z, z ∈ (C i).target →
      calibratedHodge nativeBasis (g.tensor i z) 1 (t.val i z) = t.val i z := by
    apply P043CoreCapCylinderHodgeCover.on_cover x d S hS hAb anchor I C covers L g t
    intro p
    obtain ⟨i,hi,a,ha,hA⟩ := hs p
    refine ⟨i,hi,?_⟩
    change calibratedHodge nativeBasis (g.tensor i (C i p)) 1 (project (s.val i (C i p))) =
      project (s.val i (C i p))
    rw [ha,project_alternating]
    exact hA
  obtain ⟨i,hi,a,ha,_⟩ := hs ((C j).symm z)
  have hj : z ∈ (overlap I C j i).source := ⟨hz,hi⟩
  have h : ∀ v : Fin 2 → NativeE 4, v 0 = v 1 → s.val j z v = 0 := by
    intro v hv
    have hh := covariance x d S hS hAb anchor I C covers s j i z hj v
    change s.val i (C i ((C j).symm z)) _ = _ at hh
    rw [ha] at hh
    exact hh.symm.trans (diagonal_zero a (fderiv ℝ (overlap I C j i) z) v hv)
  obtain ⟨b,hb⟩ := exists_alt (s.val j z) h
  refine ⟨t.val j z,?_,ht j z hz⟩
  change s.val j z = (project (s.val j z)).toContinuousMultilinearMap
  rw [hb,project_alternating]

#print axioms standard
#print axioms standard_zero
#print axioms standard_on_cover
end Knot036.Back.Cover
end
