import SC25DoubleBoxCut
import SC25CenteredCubeGeometry
import SC25CanonicalCubeRestriction
import SC25CanonicalInteriorCube
import SC25CanonicalInteriorSign

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set CategoryTheory DifferentialGeometry.Topology Manifold
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : T2Space (GC01.ActualAuxiliaryDouble x d n hn) :=
  GC01.actualAuxiliaryDouble_hausdorff x d n hn

theorem originalFundamental_centeredCube_of_canonical
    (i : GC01.ActualAuxiliaryDouble x d n hn → GC01.ActualDoubleGenerator x d n hn)
    (ac : ∀ q, q ∈ (correctedGeneratorChart x d n hn
      (canonicalDoubleGenerators x d n hn) (canonicalDoubleGenerators_laws x d n hn) (i q) q).source)
    (z : PD05.supportH 4 (range (GC01.inclusion (GC01.actualBoundary x d n hn) true)))
    (pos : PD05.positiveReadback 4 (PD05.trueFourPointOrientation
      (fun q => correctedGeneratorChart x d n hn (canonicalDoubleGenerators x d n hn)
        (canonicalDoubleGenerators_laws x d n hn) (i q) q) ac) z)
    (hOriginal : rationalFundamental x d n hn = (PD06.clipToRelative x d n hn 4).hom z)
    (p : SC01.Filled x d n) (hp : p ∉ GC01.actualBoundary x d n hn) (r : ℝ) (hr : 0 < r) :
    letI := capFilledChartedSpace x d n hn
    let c := extChartAt (𝓡∂4) p p
    ∀ (ht : coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) ⊆
      (extChartAt (𝓡∂4) p).target)
      (hb : chartBox x d n hn p (centeredCubeLower c r) (centeredCubeUpper c r) ⊆
        (GC01.actualBoundary x d n hn)ᶜ)
      (hBO : GC01.actualBoundary x d n hn ⊆
        (chartBox x d n hn p (centeredCubeLower c (r/2)) (centeredCubeUpper c (r/2)))ᶜ),
    let O := (chartBox x d n hn p (centeredCubeLower c (r/2)) (centeredCubeUpper c (r/2)))ᶜ
    let hm := centeredChartCube_mapsTo x d n hn p c r hr ht
    let hw := centeredChartCube_wall_avoids x d n hn p c r hr ht
    (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (ordinaryEnlargeMap x d n hn O hBO) SC20Actual.rationalCoeff) 4).hom
      (rationalFundamental x d n hn) =
    PD06.signInteger (SC09.filledSign x d n p c) •
      (DG01.RationalCap.integerToRationalRelativeH O 4).hom
        (integralRelativeHomologyMap 4
          (chartCubeMap x d n hn p (centeredCubeOrigin c r) ((2*r) • coordinatesToE4) hm)
          hw PD06.wallCubeClass) := by
  letI := capFilledChartedSpace x d n hn
  let e := extChartAt (𝓡∂4) p
  let c := e p
  dsimp only
  intro ht hb hBO
  let K := chartBox x d n hn p (centeredCubeLower c (r/2)) (centeredCubeUpper c (r/2))
  let T := doubleChartBox x d n hn p (r/2)
  let hm := centeredChartCube_mapsTo x d n hn p c r hr ht
  let hw := centeredChartCube_wall_avoids x d n hn p c r hr ht
  let G := chartCubeMap x d n hn p (centeredCubeOrigin c r) ((2*r) • coordinatesToE4) hm
  let g := PD06.capShellMaps (GC01.actualBoundary x d n hn) G true
  have hti : coordinateBox (centeredCubeLower c (r/2)) (centeredCubeUpper c (r/2)) ⊆ e.target :=
    fun w hw => ht (coordinateCube_mono c (r/2) r (by linarith) hw)
  have hbi : K ⊆ (GC01.actualBoundary x d n hn)ᶜ := by
    rintro y ⟨w,hw,hwy⟩
    exact hb ⟨w,coordinateCube_mono c (r/2) r (by linarith) hw,hwy⟩
  have hpK : p ∈ K :=
    ⟨c,center_mem_coordinateCube c (r/2) (by positivity),e.left_inv (mem_extChartAt_source p)⟩
  let q : T := ⟨GC01.inclusion (GC01.actualBoundary x d n hn) true p,⟨p,hpK,rfl⟩⟩
  let j : GC01.ActualDoubleGenerator x d n hn := Sum.inl (true,p)
  have hj : q.val ∈ (canonicalDoubleGenerators x d n hn j).source :=
    GC01.actualDoubleInteriorChart_center x d n hn true p hp
  have hg : MapsTo (⇑g) PD06.wall Tᶜ :=
    capShellMaps_support_avoids (GC01.actualBoundary x d n hn) K G hw
  obtain ⟨hgp,hQ,hunit⟩ := canonicalInteriorCube_unit x d n hn p hp
    (centeredCubeOrigin c r) (2*r) (by positivity) hm
    (centeredCube_affineCenter c r).symm
    (centeredChartCube_interior x d n hn p c r hr ht hb)
  let s := PD06.signInteger (GC01.actualDoubleGeneratorCalibration x d n hn j
    (canonicalDoubleGenerators x d n hn j q.val))
  have hrestrict := canonical_cube_support_restriction x d n hn i ac T
    (image_subset_range _ _) q j hj g hg hgp s
    (doubleChartBox_pointRestriction_injective x d n hn p hp (r/2) (by positivity) hti hbi q)
    z pos hunit
  have hclip := original_cube_clip_on_support x d n hn K hBO G hw z s hrestrict
  have hs : s = PD06.signInteger (SC09.filledSign x d n p c) :=
    congrArg PD06.signInteger (canonicalInteriorCalibration_eq x d n hn p hp)
  rw [hs,← hOriginal] at hclip
  exact hclip

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
