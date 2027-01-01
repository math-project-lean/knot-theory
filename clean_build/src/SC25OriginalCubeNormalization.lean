import SC25PhysicalChartReadback
import SC25ChartCubeClassReadback

/-! The original PD06 clamped wall cube, evaluated by the original
physical point-chart normalization. Its class is PD04.literalFourClass
with coefficient one. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000
open Set CategoryTheory DifferentialGeometry.Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry

variable {X : Type} [TopologicalSpace X] [T1Space X]

/-- Global continuous extension of the actual inverse-chart cube. The
extension is precisely the already verified original PD06 clamp. -/
def originalClampedChartCube (e : OpenPartialHomeomorph X E4)
    (box : ∀ z, PD06.clamped4 z ∈ e.target) : C(E4,X) :=
  ⟨fun z => e.symm (PD06.clamped4 z),
    e.symm.continuousOn.comp_continuous PD06.clamped4.continuous box⟩

theorem originalClampedChartCube_source (e : OpenPartialHomeomorph X E4)
    (box : ∀ z, PD06.clamped4 z ∈ e.target) (z : E4) :
    originalClampedChartCube e box z ∈ e.source := e.map_target (box z)

theorem originalClampedChartCube_coordinate (e : OpenPartialHomeomorph X E4)
    (box : ∀ z, PD06.clamped4 z ∈ e.target) (z : E4) :
    e (originalClampedChartCube e box z) = PD06.clamped4 z := e.right_inv (box z)

theorem originalClampedChartCube_avoids (e : OpenPartialHomeomorph X E4)
    (box : ∀ z, PD06.clamped4 z ∈ e.target) (p : X) (hp : p ∈ e.source)
    (inside : ∀ i : Fin 4, |(e p).ofLp i| < 1) :
    MapsTo (⇑(originalClampedChartCube e box)) PD06.wall {p}ᶜ := by
  intro z hz he
  have hc : PD06.clamped4 z = e p := by
    rw [← originalClampedChartCube_coordinate e box z, mem_singleton_iff.mp he]
  have ha := PD06.centeredClamp_avoids (e p) inside hz
  change PD06.clamped4 z - e p ≠ 0 at ha
  exact ha (by rw [hc, sub_self])

/-- Normalization of the original wall cube through an actual chart.
All map/readback conditions are proved from chart containment and the
strict interior position of the point. -/
theorem originalClampedChartCube_positive (e : OpenPartialHomeomorph X E4)
    (box : ∀ z, PD06.clamped4 z ∈ e.target) (p : X) (hp : p ∈ e.source)
    (inside : ∀ i : Fin 4, |(e p).ofLp i| < 1) :
    PD05.physicalChartToZero 4 e p hp
      (integralRelativeHomologyMap 4 (originalClampedChartCube e box)
        (originalClampedChartCube_avoids e box p hp inside) PD06.wallCubeClass) =
      PD04.literalFourClass := by
  have hmap := physicalChart_map_readback 4 e p hp (originalClampedChartCube e box)
    (originalClampedChartCube_source e box) PD06.wall
    (originalClampedChartCube_avoids e box p hp inside)
  have he : centeredChartComposition e p (originalClampedChartCube e box)
      (originalClampedChartCube_source e box) = PD06.centeredClamp (e p) := by
    apply ContinuousMap.ext
    intro z
    change PD04.shift (e p) 0 (e (originalClampedChartCube e box z)) =
      PD06.clamped4 z - e p
    rw [originalClampedChartCube_coordinate]
    simp [PD04.shift, sub_eq_add_neg]
  have hv := congrArg (fun L => L PD06.wallCubeClass) hmap
  dsimp only [LinearMap.comp_apply] at hv
  calc
    _ = (integralRelativeHomologyMap 4 (centeredChartComposition e p
        (originalClampedChartCube e box) (originalClampedChartCube_source e box))
        (centeredChartComposition_avoids e p hp (originalClampedChartCube e box)
          (originalClampedChartCube_source e box) PD06.wall
          (originalClampedChartCube_avoids e box p hp inside))) PD06.wallCubeClass := hv
    _ = (integralRelativeHomologyMap 4 (PD06.centeredClamp (e p))
        (PD06.centeredClamp_avoids (e p) inside)) PD06.wallCubeClass := by
      exact congrArg (fun L => L PD06.wallCubeClass)
        (integralRelativeHomologyMap.congr_simp 4 _ _ he
          (centeredChartComposition_avoids e p hp (originalClampedChartCube e box)
            (originalClampedChartCube_source e box) PD06.wall
            (originalClampedChartCube_avoids e box p hp inside)))
    _ = PD04.literalFourClass := PD06.actualClamp_literalFourClass (e p) inside

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
