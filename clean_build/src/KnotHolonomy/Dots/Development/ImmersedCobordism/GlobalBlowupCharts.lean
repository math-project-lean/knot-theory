import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalAttachmentRegularity

/-! # Actual lifted half-space charts covering the already constructed quotient

This file constructs the charted-space data only. Smooth cross-piece compatibility
is proved in subsequent files before the global IsManifold instance is supplied.
-/
noncomputable section
open Set Function Filter Manifold Topology
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalLocalSiteInclusion (d : ImmersedDisk K) (y : ActualDoublePoint d) : globalLocalOpen d y → GlobalBlowup d :=
  fun x => globalLocalInclusion d ⟨y, x⟩

theorem globalLocalSiteInclusion_isOpenEmbedding (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    IsOpenEmbedding (globalLocalSiteInclusion d y) :=
  (globalLocalInclusion_isOpenEmbedding d).comp IsOpenEmbedding.sigmaMk

def globalExteriorChart (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    OpenPartialHomeomorph (GlobalBlowup d) (EuclideanHalfSpace 4) :=
  (chartAt (EuclideanHalfSpace 4) a).lift_openEmbedding (globalExteriorInclusion_isOpenEmbedding d)

def globalLocalChart (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y) :
    OpenPartialHomeomorph (GlobalBlowup d) (EuclideanHalfSpace 4) :=
  (chartAt (EuclideanHalfSpace 4) x).lift_openEmbedding (globalLocalSiteInclusion_isOpenEmbedding d y)

theorem globalExteriorChart_apply (d : ImmersedDisk K) (a q : globalExteriorOpen d) :
    globalExteriorChart d a (globalExteriorInclusion d q) = chartAt (EuclideanHalfSpace 4) a q :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

theorem globalLocalChart_apply (d : ImmersedDisk K) (y : ActualDoublePoint d) (a x : globalLocalOpen d y) :
    globalLocalChart d y a (globalLocalSiteInclusion d y x) = chartAt (EuclideanHalfSpace 4) a x :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

@[simp] theorem globalExteriorChart_symm (d : ImmersedDisk K) (a : globalExteriorOpen d) (u : EuclideanHalfSpace 4) :
    (globalExteriorChart d a).symm u = globalExteriorInclusion d ((chartAt (EuclideanHalfSpace 4) a).symm u) := rfl

@[simp] theorem globalLocalChart_symm (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y)
    (u : EuclideanHalfSpace 4) :
    (globalLocalChart d y x).symm u = globalLocalSiteInclusion d y ((chartAt (EuclideanHalfSpace 4) x).symm u) := rfl

def globalPieceChart (d : ImmersedDisk K) : GlobalBlowupPieces d → OpenPartialHomeomorph (GlobalBlowup d) (EuclideanHalfSpace 4)
  | .inl a => globalExteriorChart d a
  | .inr ⟨y, x⟩ => globalLocalChart d y x

theorem globalPieceChart_mem_source (d : ImmersedDisk K) (a : GlobalBlowupPieces d) :
    globalBlowupQuotient d a ∈ (globalPieceChart d a).source := by
  cases a with
  | inl a => exact ⟨a, mem_chart_source (EuclideanHalfSpace 4) a, rfl⟩
  | inr a =>
    obtain ⟨y, x⟩ := a
    exact ⟨x, mem_chart_source (EuclideanHalfSpace 4) x, rfl⟩

def globalBlowupRepresentative (d : ImmersedDisk K) (x : GlobalBlowup d) : GlobalBlowupPieces d :=
  Classical.choose (globalBlowupQuotient_surjective d x)

theorem globalBlowupRepresentative_spec (d : ImmersedDisk K) (x : GlobalBlowup d) :
    globalBlowupQuotient d (globalBlowupRepresentative d x) = x :=
  Classical.choose_spec (globalBlowupQuotient_surjective d x)

/-- Every actual quotient point is covered by a chart lifted from one of its actual pieces. -/
instance globalBlowup_chartedSpace (d : ImmersedDisk K) : ChartedSpace (EuclideanHalfSpace 4) (GlobalBlowup d) where
  atlas := range (globalPieceChart d)
  chartAt x := globalPieceChart d (globalBlowupRepresentative d x)
  mem_chart_source x := by
    have h := globalPieceChart_mem_source d (globalBlowupRepresentative d x)
    rwa [globalBlowupRepresentative_spec d x] at h
  chart_mem_atlas x := ⟨globalBlowupRepresentative d x, rfl⟩

theorem globalExteriorChart_mem_atlas (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    globalExteriorChart d a ∈ atlas (EuclideanHalfSpace 4) (GlobalBlowup d) := ⟨.inl a, rfl⟩

theorem globalLocalChart_mem_atlas (d : ImmersedDisk K) (y : ActualDoublePoint d) (x : globalLocalOpen d y) :
    globalLocalChart d y x ∈ atlas (EuclideanHalfSpace 4) (GlobalBlowup d) := ⟨.inr ⟨y, x⟩, rfl⟩

theorem globalExterior_same_transition (d : ImmersedDisk K) (a b : globalExteriorOpen d) :
    (globalExteriorChart d a).symm.trans (globalExteriorChart d b) =
      (chartAt (EuclideanHalfSpace 4) a).symm.trans (chartAt (EuclideanHalfSpace 4) b) :=
  OpenPartialHomeomorph.lift_openEmbedding_trans _ _ _

theorem globalLocal_same_transition (d : ImmersedDisk K) (y : ActualDoublePoint d) (x z : globalLocalOpen d y) :
    (globalLocalChart d y x).symm.trans (globalLocalChart d y z) =
      (chartAt (EuclideanHalfSpace 4) x).symm.trans (chartAt (EuclideanHalfSpace 4) z) :=
  OpenPartialHomeomorph.lift_openEmbedding_trans _ _ _

/-- Charts from distinct local site pieces have genuinely empty overlap. -/
theorem globalLocal_distinct_transition_source (d : ImmersedDisk K) (i j : ActualDoublePoint d) (hij : i ≠ j)
    (x : globalLocalOpen d i) (z : globalLocalOpen d j) :
    ((globalLocalChart d i x).symm.trans (globalLocalChart d j z)).source = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro u hu
  obtain ⟨v, hv, he⟩ := hu.2
  apply hij
  exact (congrArg Sigma.fst (globalLocalInclusion_injective d he)).symm

end KnotHolonomy.Dots.Development.ImmersedCobordism
