import SC25SignedSupportEvaluation
import SC25CubeSupportGeometry

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
open Set MeasureTheory CategoryTheory DifferentialGeometry.Topology Manifold
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace
open SC01 SC09 SC20Actual

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local instance : ∀ k, AddCommGroup (Erel x d n hn k) := relativeGroups x d n hn
local instance : ∀ k, Module ℂ (Erel x d n hn k) := relativeMods x d n hn

theorem localTrace_of_signed_cube
    (p : SC01.Filled x d n) (b : E4) (r : ℝ) (hr : 0 < r)
    (hm : letI := capFilledChartedSpace x d n hn
      MapsTo (fun y => b + (r • coordinatesToE4) y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (O : Set (SC01.Filled x d n)) (hBO : GC01.actualBoundary x d n hn ⊆ O)
    (hw : MapsTo (⇑(chartCubeMap x d n hn p b (r • coordinatesToE4) hm)) PD06.wall O)
    [QuasiIso (SSetPair.chainComplexMap (nativeSupportComparison x d n hn O) rationalCoeff)]
    (β : ℤ)
    (hclass : (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (ordinaryEnlargeMap x d n hn O hBO) rationalCoeff) 4).hom
        (rationalFundamental x d n hn) =
      β • (DG01.RationalCap.integerToRationalRelativeH O 4).hom
        (integralRelativeHomologyMap 4 (chartCubeMap x d n hn p b (r • coordinatesToE4) hm) hw
          PD06.wallCubeClass))
    (a : OmegaF x d n hn 4) (K : Set (SC01.Filled x d n)) (hK : IsCompact K)
    (hzeroO : ∀ y ∈ O, a.val y = 0) :
    letI := capFilledChartedSpace x d n hn
    K ⊆ (extChartAt (𝓡∂4) p).source →
    (∀ y ∉ K, a.val y = 0) →
    (∀ y ∈ K, ∃ u ∈ Icc (0 : IF01.Coordinates 4) 1,
      extChartAt (𝓡∂4) p y = b + r • coordinatesToE4 u) →
    (∀ y ∈ K, filledSign x d n p (extChartAt (𝓡∂4) p y) = (β : ℝ)) →
    topEvaluation x d n hn raw (topRelative x d n hn a) = actualTF x d n hn a := by
  letI := capFilledChartedSpace x d n hn
  intro hKS hzeroK hcover hsign
  rw [topEvaluation_on_signed_cube x d n hn raw p b (r • coordinatesToE4) hm O hBO hw
    β hclass (topRelative x d n hn a) hzeroO]
  change β • (∫ y in Icc 0 1,
    chartCubePullback x d n hn p b (r • coordinatesToE4) a y (Pi.basisFun ℝ (Fin 4))) = _
  rw [← Int.cast_smul_eq_zsmul ℝ]
  exact signed_chartCubeIntegral_eq_TF x d n hn p b r (β : ℝ) hr a K hK
    hKS hzeroK hm hcover hsign

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
