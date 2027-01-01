import SC25CanonicalSeamCube

/-! The signed seam cube reads the original literal four-class. This is
the public physicalSeamBox normalization, with the original SC09 outward
sign and the exact canonical clock; no chosen-atlas identification is assumed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local instance : ChartedSpace PD06.Raw3 (GC01.actualBoundary x d n hn) :=
  GC01.actualBoundaryChartedSpace x d n hn

theorem canonical_labelledInteriorUnit :
    letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
    ∀ p : GC01.actualBoundary x d n hn,
      ∃ r : ℝ, 0 < r ∧
      ∃ f : C(PD04.V 3, GC01.actualBoundary x d n hn),
      ∃ G : C(PD04.V 4, SC01.Filled x d n),
        f 0 = p ∧
        (∀ y, chartAt PD06.Raw3 p (f y) = chartAt PD06.Raw3 p p + r • PD06.tanCube y) ∧
        (∀ y, G y ∈ GC01.actualBoundary x d n hn ↔
          PD06.inwardTime (canonicalCollarRadius x d n hn) y = 0) ∧
        (∀ y, y.ofLp 3 = -1 → G y = (f (PD06.tangentialProjection y)).val) ∧
        let g := PD06.capShellMaps (GC01.actualBoundary x d n hn) G true
        (∀ y, g y ∈ (canonicalDoubleGenerators x d n hn (Sum.inr p)).source ∧
          canonicalDoubleGenerators x d n hn (Sum.inr p) (g y) =
            (chartAt PD06.Raw3 p p + r • PD06.tanCube (PD06.tangentialProjection y),
              PD06.inwardTime (canonicalCollarRadius x d n hn) y)) ∧
        ∀ s ∈ Ioo (-1) 1,
          let q := g (PD06.normalAxis s)
          let σ := GC01.actualDoubleGeneratorCalibration x d n hn (Sum.inr p)
            (canonicalDoubleGenerators x d n hn (Sum.inr p) q)
          let e := PD05.convertChartModel GC01.tangentNormalSplit4.symm
            (PD05.signedNativePointChart (canonicalDoubleGenerators x d n hn (Sum.inr p)) σ
              ((canonicalDoubleGenerators_laws x d n hn).2.1 (Sum.inr p)
                (canonicalDoubleGenerators x d n hn (Sum.inr p) q)))
          ∃ (hg : MapsTo (⇑g) PD06.wall {q}ᶜ) (hq : q ∈ e.source),
            PD05.physicalChartToZero 4 e q hq
              (integralRelativeHomologyMap 4 g hg
                (PD06.signInteger (SC09.outwardBoundarySign x d n hn p (chartAt PD06.Raw3 p p)) •
                  PD06.wallCubeClass)) = PD04.literalFourClass := by
  letI := GC01.actualAuxiliaryDouble_hausdorff x d n hn
  intro p
  obtain ⟨r,hr,f,G,f0,fval,gval,mem,bot,clock⟩ := canonical_trueSeamCube x d n hn p
  refine ⟨r,hr,f,G,f0,fval,mem,bot,clock,?_⟩
  intro s hs
  exact KnotHolonomy.ContractRevision20261117.SourceForward0306.PD06.seamInteriorRead x d n hn (canonicalDoubleGenerators x d n hn)
    (canonicalDoubleGenerators_laws x d n hn) (canonicalCollarRadius x d n hn)
    (canonicalCollarRadius_spec x d n hn).1 p r hr G clock s hs

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
