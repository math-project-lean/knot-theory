import SC25SupportCubeCycle

/-! Exact homology readback of the admissible support cube to the same
original integral wall class and the fixed integer-to-rational map. -/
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
open SourceCapFilledChartedSpace SC20Actual P013Local

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (p : SC01.Filled x d n) (b : E4) (L : IF01.Coordinates 4 →L[ℝ] E4)
    (hm : letI := capFilledChartedSpace x d n hn;
      MapsTo (fun y => b + L y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (O : Set (SC01.Filled x d n)) (hBO : GC01.actualBoundary x d n hn ⊆ O)
    (hw : MapsTo (⇑(chartCubeMap x d n hn p b L hm)) PD06.wall O)

theorem ordinarySupportCubeCycle_class :
    (((ordinarySSetPair O).chainComplex rationalCoeff).homologyπ 4).hom
      (ordinarySupportCubeCycle x d n hn p b L hm O hw) =
    (DG01.RationalCap.integerToRationalRelativeH O 4).hom
      (integralRelativeHomologyMap 4 (chartCubeMap x d n hn p b L hm) hw
        PD06.wallCubeClass) := by
  unfold ordinarySupportCubeCycle
  rw [PD06.rationalCycleFromIntegral_π]
  have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (integralRelativeChainMap (chartCubeMap x d n hn p b L hm) hw) 4) PD06.wallCubeCycle
  have h := h.symm
  change ((integralRelativeChains O).homologyπ 4).hom
      ((HomologicalComplex.cyclesMap
        (integralRelativeChainMap (chartCubeMap x d n hn p b L hm) hw) 4).hom
          PD06.wallCubeCycle) =
    integralRelativeHomologyMap 4 (chartCubeMap x d n hn p b L hm) hw
      PD06.wallCubeClass at h
  change (DG01.RationalCap.integerToRationalRelativeH O 4).hom
      (((integralRelativeChains O).homologyπ 4).hom
        ((HomologicalComplex.cyclesMap
          (integralRelativeChainMap (chartCubeMap x d n hn p b L hm) hw) 4).hom
            PD06.wallCubeCycle)) = _
  exact congrArg (DG01.RationalCap.integerToRationalRelativeH O 4).hom h

theorem supportCubeCycle_ordinary :
    (HomologicalComplex.cyclesMap
      (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff) 4).hom
      (supportCubeCycle x d n hn p b L hm O hBO hw) =
        ordinarySupportCubeCycle x d n hn p b L hm O hw := by
  apply (ModuleCat.mono_iff_injective
    (((ordinarySSetPair O).chainComplex rationalCoeff).iCycles 4)).mp inferInstance
  have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff) 4)
    (supportCubeCycle x d n hn p b L hm O hBO hw)
  change (((ordinarySSetPair O).chainComplex rationalCoeff).iCycles 4).hom
      ((HomologicalComplex.cyclesMap
        (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff) 4).hom
          (supportCubeCycle x d n hn p b L hm O hBO hw)) =
    ((SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff).f 4).hom
      ((((nativeSupportPair x d n hn O).chainComplex rationalCoeff).iCycles 4).hom
        (supportCubeCycle x d n hn p b L hm O hBO hw)) at h
  rw [supportCubeCycle_value] at h
  exact h.trans (ordinarySupportCubeCycle_readback x d n hn p b L hm O hBO hw).symm

theorem supportCubeCycle_original_class :
    (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff) 4).hom
      ((((nativeSupportPair x d n hn O).chainComplex rationalCoeff).homologyπ 4).hom
        (supportCubeCycle x d n hn p b L hm O hBO hw)) =
    (DG01.RationalCap.integerToRationalRelativeH O 4).hom
      (integralRelativeHomologyMap 4 (chartCubeMap x d n hn p b L hm) hw
        PD06.wallCubeClass) := by
  have h := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff) 4)
    (supportCubeCycle x d n hn p b L hm O hBO hw)
  have h := h.symm
  change (((ordinarySSetPair O).chainComplex rationalCoeff).homologyπ 4).hom
      ((HomologicalComplex.cyclesMap
        (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff) 4).hom
          (supportCubeCycle x d n hn p b L hm O hBO hw)) = _ at h
  rw [supportCubeCycle_ordinary] at h
  exact h.symm.trans (ordinarySupportCubeCycle_class x d n hn p b L hm O hw)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
