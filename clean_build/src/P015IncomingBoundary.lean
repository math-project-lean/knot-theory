import P015IncomingProductSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original

open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by simp [E4]⟩

/-- The original incoming boundary is the native upstairs unit sphere. -/
abbrev IncomingBoundary := UnitS3

def incomingBoundaryCoordinateEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
  EuclideanSpace.equiv (Fin 3) ℝ

/-- Original native sphere charts, with only the coordinate norm presentation changed. -/
def incomingBoundaryChart (p : IncomingBoundary) :
    OpenPartialHomeomorph IncomingBoundary (Fin 3 → ℝ) :=
  (chartAt (EuclideanSpace ℝ (Fin 3)) p).trans
    incomingBoundaryCoordinateEquiv.toHomeomorph.toOpenPartialHomeomorph

theorem incomingBoundaryChart_apply (p y : IncomingBoundary) :
    incomingBoundaryChart p y =
      incomingBoundaryCoordinateEquiv (chartAt (EuclideanSpace ℝ (Fin 3)) p y) := rfl

theorem incomingBoundaryChart_symm_apply (p : IncomingBoundary) (u : Fin 3 → ℝ) :
    (incomingBoundaryChart p).symm u =
      (chartAt (EuclideanSpace ℝ (Fin 3)) p).symm (incomingBoundaryCoordinateEquiv.symm u) := rfl

theorem incomingBoundaryChart_source (p : IncomingBoundary) :
    (incomingBoundaryChart p).source = (chartAt (EuclideanSpace ℝ (Fin 3)) p).source := by
  ext y
  simp [incomingBoundaryChart]

theorem incomingBoundaryChart_target (p : IncomingBoundary) :
    (incomingBoundaryChart p).target =
      incomingBoundaryCoordinateEquiv.symm ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 3)) p).target := by
  ext u
  simp [incomingBoundaryChart]

theorem incomingBoundaryChart_center (p : IncomingBoundary) : p ∈ (incomingBoundaryChart p).source := by
  rw [incomingBoundaryChart_source]
  exact mem_chart_source _ p

theorem incomingSphereChart_transition_smooth (p q : IncomingBoundary) :
    ContDiffOn ℝ ∞
      (fun u => chartAt (EuclideanSpace ℝ (Fin 3)) q
        ((chartAt (EuclideanSpace ℝ (Fin 3)) p).symm u))
      (((chartAt (EuclideanSpace ℝ (Fin 3)) p).symm.trans
        (chartAt (EuclideanSpace ℝ (Fin 3)) q)).source) := by
  have h := StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 3))
    (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) p)
    (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) q)
  change ContDiffOn ℝ ∞
    (fun u => chartAt (EuclideanSpace ℝ (Fin 3)) q
      ((chartAt (EuclideanSpace ℝ (Fin 3)) p).symm u))
    ((id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ⁻¹' _ ∩ range id) ∧ _ at h
  simpa only [preimage_id,range_id,inter_univ] using h.1

theorem incomingBoundaryChart_overlap (p q : IncomingBoundary) :
    ((incomingBoundaryChart p).symm.trans (incomingBoundaryChart q)).source =
      incomingBoundaryCoordinateEquiv.symm ⁻¹'
        (((chartAt (EuclideanSpace ℝ (Fin 3)) p).symm.trans
          (chartAt (EuclideanSpace ℝ (Fin 3)) q)).source) := by
  ext u
  simp only [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,
    incomingBoundaryChart_target,mem_inter_iff,mem_preimage,
    incomingBoundaryChart_source,incomingBoundaryChart_symm_apply]

theorem incomingBoundaryChart_transition_smooth (p q : IncomingBoundary) :
    ContDiffOn ℝ ∞
      (fun u => incomingBoundaryChart q ((incomingBoundaryChart p).symm u))
      (((incomingBoundaryChart p).symm.trans (incomingBoundaryChart q)).source) := by
  rw [incomingBoundaryChart_overlap]
  exact incomingBoundaryCoordinateEquiv.contDiff.comp_contDiffOn
    ((incomingSphereChart_transition_smooth p q).comp
      incomingBoundaryCoordinateEquiv.symm.contDiff.contDiffOn (fun u hu => hu))

/-- Compactness chooses a finite cover of the entire native sphere, including the divisor. -/
theorem incomingBoundary_finite_cover :
    ∃ t : Finset IncomingBoundary, ∀ y : IncomingBoundary,
      ∃ p ∈ t, y ∈ (incomingBoundaryChart p).source := by
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : IncomingBoundary => (incomingBoundaryChart p).source)
    (fun p => (incomingBoundaryChart p).open_source) (by
      intro y _
      exact mem_iUnion.mpr ⟨y,incomingBoundaryChart_center y⟩)
  refine ⟨t,?_⟩
  intro y
  have h := ht (mem_univ y)
  simp only [mem_iUnion] at h
  obtain ⟨p,hp,hy⟩ := h
  exact ⟨p,hp,hy⟩

def incomingBoundaryFiniteCenters : Finset IncomingBoundary := incomingBoundary_finite_cover.choose

abbrev IncomingChartIndex := {p : IncomingBoundary // p ∈ incomingBoundaryFiniteCenters}

def incomingFixedBoundaryChart (i : IncomingChartIndex) :
    OpenPartialHomeomorph IncomingBoundary (Fin 3 → ℝ) := incomingBoundaryChart i.val

theorem incomingFixedBoundaryChart_cover (y : IncomingBoundary) :
    ∃ i : IncomingChartIndex, y ∈ (incomingFixedBoundaryChart i).source := by
  obtain ⟨p,hp,hy⟩ := incomingBoundary_finite_cover.choose_spec y
  exact ⟨⟨p,hp⟩,hy⟩

def incomingBoundaryChartedSpace : ChartedSpace (Fin 3 → ℝ) IncomingBoundary where
  atlas := range incomingBoundaryChart
  chartAt := incomingBoundaryChart
  mem_chart_source := incomingBoundaryChart_center
  chart_mem_atlas p := ⟨p,rfl⟩

theorem incomingBoundary_smoothAtlas :
    letI := incomingBoundaryChartedSpace
    IsManifold (modelWithCornersSelf ℝ (Fin 3 → ℝ)) ∞ IncomingBoundary := by
  letI := incomingBoundaryChartedSpace
  refine {compatible := ?_}
  intro e f he hf
  obtain ⟨p,rfl⟩ := he
  obtain ⟨q,rfl⟩ := hf
  change
    ContDiffOn ℝ ∞ (fun u => incomingBoundaryChart q ((incomingBoundaryChart p).symm u))
      ((id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) ⁻¹'
        (((incomingBoundaryChart p).symm.trans (incomingBoundaryChart q)).source) ∩ range id) ∧
    ContDiffOn ℝ ∞ (fun u => incomingBoundaryChart p ((incomingBoundaryChart q).symm u))
      ((id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) ⁻¹'
        (((incomingBoundaryChart q).symm.trans (incomingBoundaryChart p)).source) ∩ range id)
  simpa only [preimage_id,range_id,inter_univ] using
    And.intro (incomingBoundaryChart_transition_smooth p q) (incomingBoundaryChart_transition_smooth q p)

#print axioms incomingBoundary_finite_cover
#print axioms incomingBoundary_smoothAtlas
#print axioms incomingFixedBoundaryChart_cover

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
