import SC25PhysicalSignedCube
import SC25CenteredCubeCoordinates
import SC25CanonicalCollar

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set CategoryTheory DifferentialGeometry.Topology Manifold
open scoped Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

 theorem chartCubeMap_dilation_source (p : SC01.Filled x d n) (b : E4) (r : ℝ)
    (hm : letI := capFilledChartedSpace x d n hn
      MapsTo (fun y => b + (r • coordinatesToE4) y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (z : E4) :
    letI := capFilledChartedSpace x d n hn
    chartCubeMap x d n hn p b (r • coordinatesToE4) hm z ∈ (extChartAt (𝓡∂4) p).source := by
  letI := capFilledChartedSpace x d n hn
  exact (extChartAt (𝓡∂4) p).map_target (hm (unitClamp_mem 4 _))

 theorem chartCubeMap_dilation_coordinate (p : SC01.Filled x d n) (b : E4) (r : ℝ)
    (hm : letI := capFilledChartedSpace x d n hn
      MapsTo (fun y => b + (r • coordinatesToE4) y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (z : E4) :
    letI := capFilledChartedSpace x d n hn
    extChartAt (𝓡∂4) p (chartCubeMap x d n hn p b (r • coordinatesToE4) hm z) =
      affineCubeCenter b r + (r/2) • PD06.clamped4 z := by
  letI := capFilledChartedSpace x d n hn
  change (extChartAt (𝓡∂4) p) ((extChartAt (𝓡∂4) p).symm
    (b + r • coordinatesToE4 (centeredUnitClamp z))) = _
  have ht : b + r • coordinatesToE4 (centeredUnitClamp z) ∈
      (extChartAt (𝓡∂4) p).target :=
    hm (unitClamp_mem 4 (fun i => (z.ofLp i + 1) / 2))
  exact ((extChartAt (𝓡∂4) p).right_inv ht).trans (centeredUnitClamp_affine b r z)

 theorem canonicalInteriorCube_unit (p : SC01.Filled x d n)
    (hp : p ∉ GC01.actualBoundary x d n hn) (b : E4) (r : ℝ) (hr : 0 < r)
    (hm : letI := capFilledChartedSpace x d n hn
      MapsTo (fun y => b + (r • coordinatesToE4) y) (Icc 0 1) (extChartAt (𝓡∂4) p).target)
    (hc : letI := capFilledChartedSpace x d n hn
      extChartAt (𝓡∂4) p p = affineCubeCenter b r)
    (hinterior : ∀ z, chartCubeMap x d n hn p b (r • coordinatesToE4) hm z ∉
      GC01.actualBoundary x d n hn) :
    letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
    let Gen := canonicalDoubleGenerators x d n hn
    let law := canonicalDoubleGenerators_laws x d n hn
    let j : GC01.ActualDoubleGenerator x d n hn := Sum.inl (true,p)
    let q := GC01.inclusion (GC01.actualBoundary x d n hn) true p
    let σ := GC01.actualDoubleGeneratorCalibration x d n hn j (Gen j q)
    let Q := correctedGeneratorChart x d n hn Gen law j q
    let g := PD06.capShellMaps (GC01.actualBoundary x d n hn)
      (chartCubeMap x d n hn p b (r • coordinatesToE4) hm) true
    ∃ (hg : MapsTo (⇑g) PD06.wall {q}ᶜ) (hQ : q ∈ Q.source),
      PD05.physicalChartToZero 4 Q q hQ
        (integralRelativeHomologyMap 4 g hg
          (PD06.signInteger σ • PD06.wallCubeClass)) = PD04.literalFourClass := by
  letI := capFilledChartedSpace x d n hn
  letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
  let Gen := canonicalDoubleGenerators x d n hn
  let law := canonicalDoubleGenerators_laws x d n hn
  let j : GC01.ActualDoubleGenerator x d n hn := Sum.inl (true,p)
  let q := GC01.inclusion (GC01.actualBoundary x d n hn) true p
  let σ := GC01.actualDoubleGeneratorCalibration x d n hn j (Gen j q)
  let G := chartCubeMap x d n hn p b (r • coordinatesToE4) hm
  let g := PD06.capShellMaps (GC01.actualBoundary x d n hn) G true
  have hsource (z : E4) : G z ∈ (chartAt (EuclideanHalfSpace 4) p).source ∩
      (GC01.actualBoundary x d n hn)ᶜ := by
    refine ⟨?_,hinterior z⟩
    rw [← extChartAt_source (𝓡∂4) p]
    exact chartCubeMap_dilation_source x d n hn p b r hm z
  have hsub (z : E4) : g z ∈ (Gen j).source := by
    rw [show Gen j = GC01.actualDoubleInteriorChart x d n hn true p from rfl,
      GC01.actualDoubleInteriorChart_source]
    exact ⟨G z,hsource z,rfl⟩
  have hq : q ∈ (Gen j).source :=
    GC01.actualDoubleInteriorChart_center x d n hn true p hp
  have hclock (z : E4) : Gen j (g z) - Gen j q =
      GC01.tangentNormalSplit4 ((r/2) • PD06.clamped4 z) := by
    change GC01.actualDoubleInteriorChart x d n hn true p
        (GC01.inclusion (GC01.actualBoundary x d n hn) true (G z)) -
      GC01.actualDoubleInteriorChart x d n hn true p
        (GC01.inclusion (GC01.actualBoundary x d n hn) true p) = _
    rw [GC01.actualDoubleInteriorChart_forward x d n hn true p (G z) (hsource z),
      GC01.actualDoubleInteriorChart_forward x d n hn true p p ⟨mem_chart_source _ p,hp⟩,
      ← map_sub,chartCubeMap_dilation_coordinate x d n hn p b r hm z,hc,
      add_sub_cancel_left]
  exact physicalSignedCube_unit (Gen j) g hsub q hq σ (law.2.1 j (Gen j q))
    (r/2) (by positivity) hclock

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
