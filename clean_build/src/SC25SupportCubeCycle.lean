import SC25SupportCube
import SC25ChartCubeClassReadback

/-! The literal original wall cube gives a cycle in the actual support
quotient as soon as its boundary lies outside the support. Closedness is
reflected by the proved degreewise inclusion of admissible chains. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
open Set CategoryTheory DifferentialGeometry.Topology
open scoped Simplicial Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open SourceCapFilledChartedSpace SC20Actual P013Local

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem originalWallCubeCycle_value :
    ((integralRelativeChains PD06.wall).iCycles 4).hom PD06.wallCubeCycle =
      ((integralRelativeChainSequence PD06.wall).g.f 4).hom PD06.fourActual :=
  PD06.intCycleMorphism_value _ 3 _ PD06.wallCubeRelativeClosed

/-- Rationalization of the original pushed wall cycle in the same ordinary
support quotient used by the admissible comparison. -/
def ordinarySupportCubeCycle (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (O : Set (SC01.Filled x d n))
    (hw : MapsTo (⇑(chartCubeMap x d n hn p b L hm)) PD06.wall O) :
    ((ordinarySSetPair O).chainComplex rationalCoeff).cycles 4 :=
  PD06.rationalCycleFromIntegral (DG01.RationalCap.rationalizeRelative O) 4
    ((HomologicalComplex.cyclesMap
      (integralRelativeChainMap (chartCubeMap x d n hn p b L hm) hw) 4).hom
        PD06.wallCubeCycle)

theorem ordinarySupportCubeCycle_value (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (O : Set (SC01.Filled x d n))
    (hw : MapsTo (⇑(chartCubeMap x d n hn p b L hm)) PD06.wall O) :
    (((ordinarySSetPair O).chainComplex rationalCoeff).iCycles 4).hom
      (ordinarySupportCubeCycle x d n hn p b L hm O hw) =
    (((ordinarySSetPair O).chainComplexπ rationalCoeff).f 4).hom
      (((DG01.RationalCap.basisCoefficientChain (SC01.Filled x d n)).f 4).hom
        (chartCubeIntegerChain x d n hn p b L hm)) := by
  unfold ordinarySupportCubeCycle
  rw [PD06.rationalCycleFromIntegral_i]
  have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (integralRelativeChainMap (chartCubeMap x d n hn p b L hm) hw) 4) PD06.wallCubeCycle
  change ((integralRelativeChains O).iCycles 4).hom
      ((HomologicalComplex.cyclesMap
        (integralRelativeChainMap (chartCubeMap x d n hn p b L hm) hw) 4).hom
          PD06.wallCubeCycle) =
    ((integralRelativeChainMap (chartCubeMap x d n hn p b L hm) hw).f 4).hom
      (((integralRelativeChains PD06.wall).iCycles 4).hom PD06.wallCubeCycle) at hi
  rw [hi, originalWallCubeCycle_value]
  have hp := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f 4)
      (integralRelativeChainMap_π (chartCubeMap x d n hn p b L hm) hw)) PD06.fourActual
  change ((integralRelativeChainMap (chartCubeMap x d n hn p b L hm) hw).f 4).hom
      (((integralRelativeChainSequence PD06.wall).g.f 4).hom PD06.fourActual) =
    ((integralRelativeChainSequence O).g.f 4).hom
      (((integralSingularChainMap (chartCubeMap x d n hn p b L hm)).f 4).hom
        PD06.fourActual) at hp
  rw [hp]
  have hq := ConcreteCategory.congr_hom
    (congrArg (fun f => f.f 4) (DG01.RationalCap.rationalizeRelative_proj O))
    (((integralSingularChainMap (chartCubeMap x d n hn p b L hm)).f 4).hom PD06.fourActual)
  change _ = (((ordinarySSetPair O).chainComplexπ rationalCoeff).f 4).hom
    (((DG01.RationalCap.basisCoefficientChain (SC01.Filled x d n)).f 4).hom
      (((integralSingularChainMap (chartCubeMap x d n hn p b L hm)).f 4).hom
        PD06.fourActual)) at hq
  exact hq.trans (congrArg (fun c =>
    (((ordinarySSetPair O).chainComplexπ rationalCoeff).f 4).hom
      (((DG01.RationalCap.basisCoefficientChain (SC01.Filled x d n)).f 4).hom c))
        (chartCubeIntegerChain_push x d n hn p b L hm).symm)

theorem chartCubeIntegerChain_rationalize (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target) :
    ((DG01.RationalCap.basisCoefficientChain (SC01.Filled x d n)).f 4).hom
      (chartCubeIntegerChain x d n hn p b L hm) =
        originalQChain 4 (chartCubeIntegerChain x d n hn p b L hm) := by
  simp only [chartCubeIntegerChain, ExceptionalPairing.cubeChain, map_sum, map_zsmul,
    Equiv.symm_apply_apply, DG01.RationalCap.basisCoefficientChain_generators,
    originalQChain_generator]

theorem ordinarySupportCubeCycle_readback (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (O : Set (SC01.Filled x d n)) (hBO : GC01.actualBoundary x d n hn ⊆ O)
    (hw : MapsTo (⇑(chartCubeMap x d n hn p b L hm)) PD06.wall O) :
    (((ordinarySSetPair O).chainComplex rationalCoeff).iCycles 4).hom
      (ordinarySupportCubeCycle x d n hn p b L hm O hw) =
    ((SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff).f 4).hom
      (supportCubeChain x d n hn p b L hm O hBO) := by
  rw [ordinarySupportCubeCycle_value, chartCubeIntegerChain_rationalize,
    supportCubeChain_ordinary]

theorem supportCubeChain_closed (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (O : Set (SC01.Filled x d n)) (hBO : GC01.actualBoundary x d n hn ⊆ O)
    (hw : MapsTo (⇑(chartCubeMap x d n hn p b L hm)) PD06.wall O) :
    (((nativeSupportPair x d n hn O).chainComplex rationalCoeff).d 4 3).hom
      (supportCubeChain x d n hn p b L hm O hBO) = 0 := by
  apply nativeSupport_closed_of_ordinary x d n hn O
  rw [← ordinarySupportCubeCycle_readback x d n hn p b L hm O hBO hw]
  exact ConcreteCategory.congr_hom
    (((ordinarySSetPair O).chainComplex rationalCoeff).iCycles_d 4 3)
    (ordinarySupportCubeCycle x d n hn p b L hm O hw)

def supportCubeCycle (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (O : Set (SC01.Filled x d n)) (hBO : GC01.actualBoundary x d n hn ⊆ O)
    (hw : MapsTo (⇑(chartCubeMap x d n hn p b L hm)) PD06.wall O) :
    ((nativeSupportPair x d n hn O).chainComplex rationalCoeff).cycles 4 :=
  PD06.rationalCycleFromIntegral (𝟙 _) 4
    ((PD06.intCycleMorphism
      (DG01.RationalCap.asIntegerComplex.obj
        ((nativeSupportPair x d n hn O).chainComplex rationalCoeff)) 3
      (supportCubeChain x d n hn p b L hm O hBO)
      (supportCubeChain_closed x d n hn p b L hm O hBO hw)).hom 1)

theorem supportCubeCycle_value (p : SC01.Filled x d n) (b : E4)
    (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (O : Set (SC01.Filled x d n)) (hBO : GC01.actualBoundary x d n hn ⊆ O)
    (hw : MapsTo (⇑(chartCubeMap x d n hn p b L hm)) PD06.wall O) :
    (((nativeSupportPair x d n hn O).chainComplex rationalCoeff).iCycles 4).hom
      (supportCubeCycle x d n hn p b L hm O hBO hw) =
        supportCubeChain x d n hn p b L hm O hBO := by
  unfold supportCubeCycle
  rw [PD06.rationalCycleFromIntegral_i]
  exact PD06.intCycleMorphism_value _ 3 _ _

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
