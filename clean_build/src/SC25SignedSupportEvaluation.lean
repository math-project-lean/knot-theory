import SC25SupportCubeHomology
import SC25SupportRepresentative
import SC25TraceCalibration

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set MeasureTheory CategoryTheory DifferentialGeometry.Topology
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace
open SC01 SC20Actual P013Local

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

/-- Once the original ordinary fundamental restriction is identified with
the signed original cube, the actual SC22 integration map evaluates it
by that cube's literal coordinate integral. -/
theorem topEvaluation_on_signed_cube
    (p : SC01.Filled x d n) (b : E4) (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (O : Set (SC01.Filled x d n)) (hBO : GC01.actualBoundary x d n hn ⊆ O)
    (hw : MapsTo (⇑(chartCubeMap x d n hn p b L hm)) PD06.wall O)
    [QuasiIso (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff)]
    (β : ℤ)
    (hclass : (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (ordinaryEnlargeMap x d n hn O hBO) rationalCoeff) 4).hom
        (rationalFundamental x d n hn) =
      β • (DG01.RationalCap.integerToRationalRelativeH O 4).hom
        (integralRelativeHomologyMap 4 (chartCubeMap x d n hn p b L hm) hw PD06.wallCubeClass))
    (a : Erel x d n hn 4) (hzero : ∀ y ∈ O, a.val.val y = 0) :
    topEvaluation x d n hn raw a =
      β • (∫ y in Icc 0 1, chartCubePullback x d n hn p b L a.val y (Pi.basisFun ℝ (Fin 4))) := by
  let z := supportCubeCycle x d n hn p b L hm O hBO hw
  have hz : (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff) 4).hom
        ((((nativeSupportPair x d n hn O).chainComplex rationalCoeff).homologyπ 4).hom (β • z)) =
      (HomologicalComplex.homologyMap
        (SSetPair.chainComplexMap (ordinaryEnlargeMap x d n hn O hBO) rationalCoeff) 4).hom
          (rationalFundamental x d n hn) := by
    rw [map_zsmul,map_zsmul]
    exact (congrArg (fun v => β • v)
      (supportCubeCycle_original_class x d n hn p b L hm O hBO hw)).trans hclass.symm
  rw [topEvaluation_on_support_cycle x d n hn raw O hBO a hzero
    (every_top_relative_closed x d n hn a) (β • z) hz]
  rw [map_zsmul,map_zsmul]
  change β • (nativeSupportIntegral x d n hn O 4 a.val hzero).hom
      ((((nativeSupportPair x d n hn O).chainComplex rationalCoeff).iCycles 4).hom
        (supportCubeCycle x d n hn p b L hm O hBO hw)) = _
  rw [supportCubeCycle_value,supportCubeChain_integral]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
