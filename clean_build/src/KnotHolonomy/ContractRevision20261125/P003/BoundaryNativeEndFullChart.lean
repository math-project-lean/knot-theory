import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndChart

/-!
The original native tube with the original end-time coordinate is a genuine
four-dimensional partial diffeomorphism into the original completion.
The inverse smoothness is obtained from the original open embedding and
immersion, without adding an inverse-regularity hypothesis.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndFullChart
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.SphereIntegration
open BoundaryNativeEndChart

universe u
variable {K : Representative} {d : ImmersedDisk K}

abbrev fullEndSource := Source × Completion.PositiveTime
abbrev fullEndModel := sourceModel.prod 𝓘(ℝ, ℝ)

theorem openEndMap_isOpenEmbedding (G : Completion.Geometry d) (side : Bool) :
    IsOpenEmbedding (ASDGeometry.openEndMap (d := d) side) := by
  cases side with
  | false => exact G.innerOpenEnd_openEmbedding
  | true => exact G.outerOpenEnd_openEmbedding

theorem openEndMap_isImmersion (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    IsImmersion Completion.ambientEndModel (𝓡 4) ∞
      (ASDGeometry.openEndMap (d := d) side) := by
  let ambientCharts := G.ambientCharts
  cases side with
  | false => exact G.innerOpenEnd_immersion
  | true => exact G.outerOpenEnd_immersion

def openEndHomeomorph (G : Completion.Geometry d) (side : Bool) :
    OpenPartialHomeomorph (UnitS3 × Completion.PositiveTime) (Completion.Ambient d) := by
  letI : Nonempty (UnitS3 × Completion.PositiveTime) :=
    ⟨(K 1, ⟨1, by change (0 : ℝ) < 1; norm_num⟩)⟩
  exact (openEndMap_isOpenEmbedding G side).toOpenPartialHomeomorph _

@[simp] theorem openEndHomeomorph_apply (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime) :
    openEndHomeomorph G side p = ASDGeometry.openEndMap (d := d) side p := rfl

@[simp] theorem openEndHomeomorph_source (G : Completion.Geometry d) (side : Bool) :
    (openEndHomeomorph G side).source = univ := rfl

theorem openEndHomeomorph_symm_smooth (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    ContMDiffOn (𝓡 4) Completion.ambientEndModel ∞ (openEndHomeomorph G side).symm
      (openEndHomeomorph G side).target := by
  let ambientCharts := G.ambientCharts
  let ambientManifold := G.ambientManifold
  intro x hx
  let H := openEndHomeomorph G side
  have hi := (openEndMap_isImmersion G side).isImmersionAt (H.symm x)
  have hc : ContinuousAt H.symm x :=
    H.continuousOn_symm.continuousAt (H.open_target.mem_nhds hx)
  have he : (ASDGeometry.openEndMap (d := d) side ∘ H.symm) =ᶠ[𝓝 x] id := by
    filter_upwards [H.open_target.mem_nhds hx] with y hy
    exact H.right_inv hy
  exact ((ContMDiffAt.iff_comp_isImmersionAt hi).2
    ⟨hc, contMDiffAt_id.congr_of_eventuallyEq he⟩).contMDiffWithinAt

def openEndDiffeomorph (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    PartialDiffeomorph Completion.ambientEndModel (𝓡 4)
      (UnitS3 × Completion.PositiveTime) (Completion.Ambient d) ∞ := by
  letI := G.ambientCharts
  exact
    { toPartialEquiv := (openEndHomeomorph G side).toPartialEquiv
      open_source := (openEndHomeomorph G side).open_source
      open_target := (openEndHomeomorph G side).open_target
      contMDiffOn_toFun := (openEndMap_isImmersion G side).contMDiff.contMDiffOn
      contMDiffOn_invFun := openEndHomeomorph_symm_smooth G side }

def tubeWithTimeDiffeomorph (Y : Representative) :
    PartialDiffeomorph fullEndModel Completion.ambientEndModel
      fullEndSource (UnitS3 × Completion.PositiveTime) ∞ :=
  { toPartialEquiv := ((tubularHomeomorph Y).prod
      (OpenPartialHomeomorph.refl Completion.PositiveTime)).toPartialEquiv
    open_source := (tubularHomeomorph Y).open_source.prod isOpen_univ
    open_target := (tubularHomeomorph Y).open_target.prod isOpen_univ
    contMDiffOn_toFun :=
      (tubeMap_contMDiff Y).contMDiffOn.prodMap contMDiff_id.contMDiffOn
    contMDiffOn_invFun :=
      (tubularHomeomorph_contMDiffOn_symm Y).prodMap contMDiff_id.contMDiffOn }

def fullEndTubePoint (side : Bool) (p : fullEndSource) : Completion.Ambient d :=
  ASDGeometry.openEndMap (d := d) side
    (tubeMap (ASDGeometry.endKnot (K := K) side) p.1, p.2)

def fullEndDiffeomorph (G : Completion.Geometry d) (side : Bool) :
    letI := G.ambientCharts
    PartialDiffeomorph fullEndModel (𝓡 4) fullEndSource (Completion.Ambient d) ∞ := by
  letI := G.ambientCharts
  exact (tubeWithTimeDiffeomorph (ASDGeometry.endKnot (K := K) side)).trans
    (openEndDiffeomorph G side)

@[simp] theorem fullEndDiffeomorph_apply (G : Completion.Geometry d) (side : Bool)
    (p : fullEndSource) : fullEndDiffeomorph G side p = fullEndTubePoint (d := d) side p := rfl

theorem fullEndDiffeomorph_mem_source (G : Completion.Geometry d) (side : Bool)
    (p : fullEndSource) : p ∈ (fullEndDiffeomorph G side).source ↔
      p.1 ∈ BoundaryFullCore.fullDomain (ASDGeometry.endKnot (K := K) side) := by
  change (p ∈ (tubularHomeomorph (ASDGeometry.endKnot (K := K) side)).source ×ˢ univ ∧
    (tubeMap (ASDGeometry.endKnot (K := K) side) p.1, p.2) ∈ univ) ↔ _
  simp only [mem_prod, mem_univ, and_true]
  rfl

theorem fullEndTubePoint_isLocalDiffeomorph (G : Completion.Geometry d) (side : Bool)
    (p : fullEndSource)
    (hp : p.1 ∈ BoundaryFullCore.fullDomain (ASDGeometry.endKnot (K := K) side)) :
    letI := G.ambientCharts
    IsLocalDiffeomorphAt fullEndModel (𝓡 4) ∞
      (fullEndTubePoint (d := d) side) p := by
  let ambientCharts := G.ambientCharts
  exact ⟨fullEndDiffeomorph G side,
    (fullEndDiffeomorph_mem_source G side p).2 hp, fun _ _ => rfl⟩

/-- The fixed-time three-dimensional map used previously is the exact slice
of this genuine four-dimensional local diffeomorphism. -/
theorem fullEndTubePoint_slice (side : Bool) (t : Completion.PositiveTime) (x : Source) :
    fullEndTubePoint (d := d) side (x, t) = endTubePoint (d := d) side t x := rfl

def fullEndChartDiffeomorph (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) :
    PartialDiffeomorph fullEndModel 𝓘(ℝ, Model 4) fullEndSource (Model 4) ∞ := by
  letI := G.ambientCharts
  let invC : PartialDiffeomorph (𝓡 4) 𝓘(ℝ, Model 4)
      (Completion.Ambient d) (Model 4) ∞ :=
    { toPartialEquiv := C.chart.symm.toPartialEquiv
      open_source := C.chart.open_target
      open_target := C.chart.open_source
      contMDiffOn_toFun := C.smooth_inverse
      contMDiffOn_invFun := C.smooth }
  exact (fullEndDiffeomorph G side).trans invC

@[simp] theorem fullEndChartDiffeomorph_apply (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) (p : fullEndSource) :
    fullEndChartDiffeomorph G C side p = C.chart.symm (fullEndTubePoint (d := d) side p) := rfl

#print axioms openEndHomeomorph_symm_smooth
#print axioms fullEndTubePoint_isLocalDiffeomorph
#print axioms fullEndChartDiffeomorph

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeEndFullChart
