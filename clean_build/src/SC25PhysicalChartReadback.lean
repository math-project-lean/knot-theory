import SC25LocalChartReadback

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]

def centeredChartComposition (e : OpenPartialHomeomorph Y E4) (p : Y)
    (f : C(X,Y)) (hf : ∀ z, f z ∈ e.source) : C(X,E4) :=
  (PD04.shift (e p) 0 : C(E4,E4)).comp (chartComposition e f hf)

theorem centeredChartComposition_avoids (e : OpenPartialHomeomorph Y E4) (p : Y)
    (hp : p ∈ e.source) (f : C(X,Y)) (hf : ∀ z, f z ∈ e.source)
    (A : Set X) (ha : MapsTo (⇑f) A {p}ᶜ) :
    MapsTo (⇑(centeredChartComposition e p f hf)) A {0}ᶜ :=
  (PD04.shift_avoids (e p) 0).comp (chartComposition_avoids e p hp f hf A ha)

/-- Physical normalization commutes with any continuous relative map
contained in the chart, with the original recentering convention. -/
theorem physicalChart_map_readback (k : ℕ) (e : OpenPartialHomeomorph Y E4) (p : Y)
    (hp : p ∈ e.source) (f : C(X,Y)) (hf : ∀ z, f z ∈ e.source)
    (A : Set X) (ha : MapsTo (⇑f) A {p}ᶜ) :
    PD05.physicalChartToZero k e p hp ∘ₗ integralRelativeHomologyMap k f ha =
      integralRelativeHomologyMap k (centeredChartComposition e p f hf)
        (centeredChartComposition_avoids e p hp f hf A ha) := by
  have hchart := localChart_map_readback k e p hp f hf A ha
  have hcomp := integralRelativeHomologyMap_comp k (chartComposition e f hf)
    (PD04.shift (e p) 0 : C(E4,E4))
    (chartComposition_avoids e p hp f hf A ha) (PD04.shift_avoids (e p) 0)
  ext z
  change PD05.physicalChartToZero k e p hp (integralRelativeHomologyMap k f ha z) = _
  calc
    _ = PD04.shiftZ k (e p) 0
        ((integralLocalHomologyOpenPartialHomeomorphIso k e p hp).hom.hom
          (integralRelativeHomologyMap k f ha z)) :=
      PD05.physicalChartToZero_readback k e p hp _
    _ = PD04.shiftZ k (e p) 0
        (integralRelativeHomologyMap k (chartComposition e f hf)
          (chartComposition_avoids e p hp f hf A ha) z) :=
      congrArg (PD04.shiftZ k (e p) 0) (congrArg (fun L => L z) hchart)
    _ = _ := (congrArg (fun L => L z) hcomp).symm

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
