import KnotHolonomy.ContractRevision20261109.SourceActualCapLocalNativeTube
import KnotHolonomy.ContractRevision20261109.SourceCapPointMeridianCharacter

/-!
The actual original local normal tube is homotoped by contracting only its
cap coordinate inside the supplied contractible HALF-chart. This gives an
actual equality of the original linking character on every local loop and
on its fixed-cap-point normal loop. It imposes no global longitudinal
vanishing or phase root.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapLocalBaseRetraction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapContractibleCharts SourceNativeProductAngleCover SourceActualCapLocalNativeTube
open SourceCapPointMeridianCharacter

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

abbrev CapLocalPuncturedParameters (p : CapSurface x) :=
  capContractibleChart x d p × puncturedNativeDisk (capLocalNativeRadius x d)

def capLocalCenterRetraction (p : CapSurface x) :
    C(CapLocalPuncturedParameters x d p,CapLocalPuncturedParameters x d p) where
  toFun q := (capContractibleChartPoint x d p,q.2)
  continuous_toFun := continuous_const.prodMk continuous_snd

def capLocalBaseContraction (p : CapSurface x) :
    (ContinuousMap.id (CapLocalPuncturedParameters x d p)).Homotopy
      (capLocalCenterRetraction x d p) where
  toFun tq := (capContractibleChartContraction x d p (tq.1,tq.2.1),tq.2.2)
  continuous_toFun :=
    ((capContractibleChartContraction x d p).continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)
  map_zero_left q := Prod.ext ((capContractibleChartContraction x d p).map_zero_left q.1) rfl
  map_one_left q := Prod.ext ((capContractibleChartContraction x d p).map_one_left q.1) rfl

theorem capLocalBaseContraction_fixed (p : CapSurface x) (t : unitInterval)
    (v : puncturedNativeDisk (capLocalNativeRadius x d)) :
    capLocalBaseContraction x d p (t,(capContractibleChartPoint x d p,v))=
      (capContractibleChartPoint x d p,v) :=
  Prod.ext (capContractibleChartContraction_fixed x d p t) rfl

def capLocalFixedPointTube (p : CapSurface x) :
    C(puncturedNativeDisk (capLocalNativeRadius x d),SourceCapComplement x d) where
  toFun v := capLocalNativePuncturedTube x d p (capContractibleChartPoint x d p,v)
  continuous_toFun := (capLocalNativePuncturedTube x d p).continuous.comp
    (continuous_const.prodMk continuous_id)

def capLocalTubeBaseHomotopy (p : CapSurface x) :
    (capLocalNativePuncturedTube x d p).Homotopy
      ((capLocalFixedPointTube x d p).comp ContinuousMap.snd) where
  toFun tq := capLocalNativePuncturedTube x d p (capLocalBaseContraction x d p tq)
  continuous_toFun := (capLocalNativePuncturedTube x d p).continuous.comp
    (capLocalBaseContraction x d p).continuous
  map_zero_left q := congrArg (capLocalNativePuncturedTube x d p)
    ((capLocalBaseContraction x d p).map_zero_left q)
  map_one_left q := congrArg (capLocalNativePuncturedTube x d p)
    ((capLocalBaseContraction x d p).map_one_left q)

theorem capLocalTubeBaseHomotopy_fixed (p : CapSurface x) (t : unitInterval)
    (v : puncturedNativeDisk (capLocalNativeRadius x d)) :
    capLocalTubeBaseHomotopy x d p (t,(capContractibleChartPoint x d p,v))=
      capLocalFixedPointTube x d p v :=
  congrArg (capLocalNativePuncturedTube x d p) (capLocalBaseContraction_fixed x d p t v)

/-- Every actual local loop has the same ORIGINAL linking character as
its fixed-cap-point normal-coordinate loop. The equality is supplied by
an actual tube homotopy and the already proved base-change invariance. -/
theorem capLocalTube_linking_eq_normal_loop (p : CapSurface x)
    (q : CapLocalPuncturedParameters x d p)
    (g : FundamentalGroup (CapLocalPuncturedParameters x d p) q) :
    capLinkingCharacterAt x d (capLocalNativePuncturedTube x d p q)
      (FundamentalGroup.map (capLocalNativePuncturedTube x d p) q g)=
    capLinkingCharacterAt x d (capLocalFixedPointTube x d p q.2)
      (FundamentalGroup.map (capLocalFixedPointTube x d p) q.2
        (FundamentalGroup.map ContinuousMap.snd q g)) := by
  have h := (capLocalTubeBaseHomotopy x d p).fundamentalGroupMulEquivOfPath_evalAt_map q g
  have hb := capLinkingCharacterAt_baseChange x d
    ((capLocalTubeBaseHomotopy x d p).evalAt q)
    (FundamentalGroup.map (capLocalNativePuncturedTube x d p) q g)
  rw [h] at hb
  rw [FundamentalGroup.map_comp] at hb
  exact hb.symm

#print axioms capLocalBaseContraction
#print axioms capLocalTubeBaseHomotopy_fixed
#print axioms capLocalTube_linking_eq_normal_loop
end KnotHolonomy.ContractRevision20261109.SourceActualCapLocalBaseRetraction
