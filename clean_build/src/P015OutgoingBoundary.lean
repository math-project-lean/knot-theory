import GG40CP009NOriginalBoundaryGraph
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundarySmoothAtlas
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOriginalBoundaryOrientation

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open Set Function Topology Filter
open scoped ContDiff Topology Manifold
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

/-- The literal outgoing filled boundary, including every native sheet and divisor point. -/
abbrev OutgoingBoundary := GG25Canonical.originalFullBoundary x d n

abbrev outgoingBoundaryHomeomorph :=
  GG40OriginalCollar.gc01ActualBoundaryOriginalGG25Homeomorph x d n hn

/-- The original GC01 boundary chart, transported along the proved all-point graph.
Its index remains the original native boundary point. -/
def outgoingBoundaryChart (p : GC01.actualBoundary x d n hn) :
    OpenPartialHomeomorph (OutgoingBoundary x d n) (Fin 3 → ℝ) :=
  (outgoingBoundaryHomeomorph x d n hn).symm.toOpenPartialHomeomorph.trans
    (GC01.actualBoundaryPartialChart x d n hn p)

theorem outgoingBoundaryChart_apply (p : GC01.actualBoundary x d n hn)
    (y : OutgoingBoundary x d n) :
    outgoingBoundaryChart x d n hn p y =
      GC01.actualBoundaryPartialChart x d n hn p
        ((outgoingBoundaryHomeomorph x d n hn).symm y) := rfl

theorem outgoingBoundaryChart_symm_apply (p : GC01.actualBoundary x d n hn)
    (u : Fin 3 → ℝ) :
    (outgoingBoundaryChart x d n hn p).symm u =
      outgoingBoundaryHomeomorph x d n hn
        ((GC01.actualBoundaryPartialChart x d n hn p).symm u) := rfl

theorem outgoingBoundaryChart_source (p : GC01.actualBoundary x d n hn) :
    (outgoingBoundaryChart x d n hn p).source =
      (outgoingBoundaryHomeomorph x d n hn).symm ⁻¹'
        (GC01.actualBoundaryPartialChart x d n hn p).source := by
  ext y
  simp [outgoingBoundaryChart]

theorem outgoingBoundaryChart_target (p : GC01.actualBoundary x d n hn) :
    (outgoingBoundaryChart x d n hn p).target =
      (GC01.actualBoundaryPartialChart x d n hn p).target := by
  ext u
  simp [outgoingBoundaryChart]

theorem outgoingBoundaryChart_transition (p q : GC01.actualBoundary x d n hn) :
    (fun u => outgoingBoundaryChart x d n hn q
      ((outgoingBoundaryChart x d n hn p).symm u)) =
    (fun u => GC01.actualBoundaryPartialChart x d n hn q
      ((GC01.actualBoundaryPartialChart x d n hn p).symm u)) := by
  funext u
  simp only [outgoingBoundaryChart_apply, outgoingBoundaryChart_symm_apply,
    Homeomorph.symm_apply_apply]

theorem outgoingBoundaryChart_overlap (p q : GC01.actualBoundary x d n hn) :
    ((outgoingBoundaryChart x d n hn p).symm.trans
      (outgoingBoundaryChart x d n hn q)).source =
    ((GC01.actualBoundaryPartialChart x d n hn p).symm.trans
      (GC01.actualBoundaryPartialChart x d n hn q)).source := by
  ext u
  simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    outgoingBoundaryChart_target, mem_inter_iff, mem_preimage,
    outgoingBoundaryChart_source, outgoingBoundaryChart_symm_apply,
    Homeomorph.symm_apply_apply]

theorem outgoingBoundaryChart_transition_smooth
    (p q : GC01.actualBoundary x d n hn) :
    ContDiffOn ℝ ∞
      (fun u => outgoingBoundaryChart x d n hn q
        ((outgoingBoundaryChart x d n hn p).symm u))
      (((outgoingBoundaryChart x d n hn p).symm.trans
        (outgoingBoundaryChart x d n hn q)).source) := by
  rw [outgoingBoundaryChart_transition, outgoingBoundaryChart_overlap]
  exact GC01.actualBoundaryPartialChart_transition_smooth x d n hn p q

/-- Actual three-dimensional smooth atlas on the unchanged GG25 full boundary. -/
def outgoingBoundaryChartedSpace : ChartedSpace (Fin 3 → ℝ) (OutgoingBoundary x d n) where
  atlas := range (outgoingBoundaryChart x d n hn)
  chartAt y := outgoingBoundaryChart x d n hn
    ((outgoingBoundaryHomeomorph x d n hn).symm y)
  mem_chart_source y := by
    rw [outgoingBoundaryChart_source]
    exact GC01.actualBoundaryPartialChart_center x d n hn _
  chart_mem_atlas y := ⟨_, rfl⟩

theorem outgoingBoundary_smoothAtlas :
    letI := outgoingBoundaryChartedSpace x d n hn
    IsManifold (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞ (OutgoingBoundary x d n) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  refine { compatible := ?_ }
  intro e f he hf
  obtain ⟨p,rfl⟩ := he
  obtain ⟨q,rfl⟩ := hf
  have hpq := outgoingBoundaryChart_transition_smooth x d n hn p q
  have hqp := outgoingBoundaryChart_transition_smooth x d n hn q p
  change
    ContDiffOn ℝ ∞ (fun u => outgoingBoundaryChart x d n hn q
      ((outgoingBoundaryChart x d n hn p).symm u))
      ((id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) ⁻¹'
        (((outgoingBoundaryChart x d n hn p).symm.trans
          (outgoingBoundaryChart x d n hn q)).source) ∩ range id) ∧
    ContDiffOn ℝ ∞ (fun u => outgoingBoundaryChart x d n hn p
      ((outgoingBoundaryChart x d n hn q).symm u))
      ((id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) ⁻¹'
        (((outgoingBoundaryChart x d n hn q).symm.trans
          (outgoingBoundaryChart x d n hn p)).source) ∩ range id)
  simpa only [preimage_id,range_id,inter_univ] using And.intro hpq hqp

/-- The finite chart indices are exactly GC01's original chosen centres. -/
abbrev OutgoingChartIndex := GC01.ActualBoundaryChartIndex x d n hn

def outgoingFixedBoundaryChart (i : OutgoingChartIndex x d n hn) :
    OpenPartialHomeomorph (OutgoingBoundary x d n) (Fin 3 → ℝ) :=
  outgoingBoundaryChart x d n hn i.val

theorem outgoingFixedBoundaryChart_cover (y : OutgoingBoundary x d n) :
    ∃ i : OutgoingChartIndex x d n hn,
      y ∈ (outgoingFixedBoundaryChart x d n hn i).source := by
  let b := (outgoingBoundaryHomeomorph x d n hn).symm y
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp
    (GC01.actualBoundaryChartSource_cover x d n hn b.property)
  refine ⟨i, ?_⟩
  rw [outgoingFixedBoundaryChart, outgoingBoundaryChart_source]
  exact hi

/-- Original normal-first boundary orientation, in the actual transported chart. -/
def outgoingBoundaryOrientation (p : GC01.actualBoundary x d n hn) (u : Fin 3 → ℝ) : ℝ :=
  GC01.actualBoundaryCoordinateCalibration x d n hn p u

theorem outgoingBoundaryOrientation_sq (p : GC01.actualBoundary x d n hn) (u : Fin 3 → ℝ) :
    outgoingBoundaryOrientation x d n hn p u ^ 2 = 1 :=
  GC01.actualBoundaryCoordinateCalibration_sq x d n hn p u

theorem outgoingBoundaryOrientation_transition
    (p q : GC01.actualBoundary x d n hn) (u : Fin 3 → ℝ)
    (hu : u ∈ ((outgoingBoundaryChart x d n hn p).symm.trans
      (outgoingBoundaryChart x d n hn q)).source) :
    let B := fun z => outgoingBoundaryChart x d n hn q
      ((outgoingBoundaryChart x d n hn p).symm z)
    0 < outgoingBoundaryOrientation x d n hn q (B u) *
      (fderiv ℝ B u).toLinearMap.det * outgoingBoundaryOrientation x d n hn p u := by
  rw [outgoingBoundaryChart_overlap] at hu
  dsimp only
  rw [outgoingBoundaryChart_transition]
  exact GC01.actualBoundaryTransition_calibrated_positive x d n hn p q u hu

#print axioms outgoingBoundary_smoothAtlas
#print axioms outgoingFixedBoundaryChart_cover
#print axioms outgoingBoundaryOrientation_transition

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
