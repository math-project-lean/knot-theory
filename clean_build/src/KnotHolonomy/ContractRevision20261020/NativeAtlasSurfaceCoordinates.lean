import KnotHolonomy.ContractRevision20261020.NativeAtlasTransitionDifferential
import KnotHolonomy.ContractRevision20261020.NativeSurfaceEndRegularity

/-! The restriction of a genuine atlas change to the actual singular
surface is the literal adapted surface-coordinate change. Its derivative
therefore transforms the SAME surface tangent vectors in both slots. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeAtlasSurfaceCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeAxisCurvatureUniqueness NativeSurfaceEndRegularity

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem actualSurfaceCoordinates_axis (C : ASDGeometry.AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    ASDGeometry.normalProjection (C.chart.symm (Completion.surfaceMap d p)) = 0 := by
  apply (normalProjection_eq_zero_iff _).mpr
  apply (C.surface_iff _ (C.chart.map_target hp)).mp
  rw [C.chart.right_inv hp]
  exact mem_range_self p

theorem actualSurfaceCoordinates_base (nu : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    (p : Completion.Surface d) (hp : Completion.surfaceMap d p ∈ C.chart.target) :
    ASDGeometry.uniformizingMap G nu C (C.chart.symm (Completion.surfaceMap d p)) =
      Completion.surfaceMap d p := by
  change C.chart (ASDGeometry.normalUniformizingCoordinates nu
    (C.chart.symm (Completion.surfaceMap d p))) = _
  rw [normalUniformizingCoordinates_eq_self_of_axis nu _
    (actualSurfaceCoordinates_axis G C p hp),C.chart.right_inv hp]

variable {G} (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
  (C C' : OrbifoldChart E nu omega) (H : OrbifoldTransition E C C')

theorem actualAtlasTransition_surfaceCoordinates_eq (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.chart.target)
    (hz : C.chart.chart.symm (Completion.surfaceMap d p) ∈ H.change.source) :
    C'.chart.chart.symm (Completion.surfaceMap d p) =
      H.change (C.chart.chart.symm (Completion.surfaceMap d p)) := by
  let z := C.chart.chart.symm (Completion.surfaceMap d p)
  have hbase := (H.base_agreement z hz).trans (actualSurfaceCoordinates_base G nu C.chart p hp)
  have hw := H.target_subset (H.change.map_source hz)
  have haxis : ASDGeometry.normalProjection (H.change z) = 0 :=
    (actualUniformizingMap_surface_iff G nu C'.chart (H.change z) hw).mp
      (by rw [hbase]; exact mem_range_self p)
  have hsource : H.change z ∈ C'.chart.chart.source := by
    change ASDGeometry.normalUniformizingCoordinates nu (H.change z) ∈ C'.chart.chart.source at hw
    simpa only [normalUniformizingCoordinates_eq_self_of_axis nu _ haxis] using hw
  have hchart : C'.chart.chart (H.change z) = Completion.surfaceMap d p := by
    change C'.chart.chart (ASDGeometry.normalUniformizingCoordinates nu (H.change z)) = _ at hbase
    simpa only [normalUniformizingCoordinates_eq_self_of_axis nu _ haxis] using hbase
  exact (congrArg C'.chart.chart.symm hchart.symm).trans (C'.chart.chart.left_inv hsource)

theorem actualAtlasTransition_surfaceCoordinates_germ (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.chart.target)
    (hz : C.chart.chart.symm (Completion.surfaceMap d p) ∈ H.change.source) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    (fun q : Completion.Surface d => C'.chart.chart.symm (Completion.surfaceMap d q)) =ᶠ[𝓝 p]
      H.change ∘ (fun q : Completion.Surface d => C.chart.chart.symm (Completion.surfaceMap d q)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  have hsurface := G.surfaceEmbedding.contMDiff.continuous.continuousAt
    (x := p)
  have hcoord := (surfaceChartCoordinates_contMDiffAt G C.chart p hp).continuousAt
  filter_upwards [hsurface.preimage_mem_nhds (C.chart.chart.open_target.mem_nhds hp),
    hcoord.preimage_mem_nhds (H.change.open_source.mem_nhds hz)] with q hq hqH
  exact actualAtlasTransition_surfaceCoordinates_eq E C C' H q hq hqH

theorem actualAtlasTransition_surfaceCoordinates_mfderiv (p : Completion.Surface d)
    (hp : Completion.surfaceMap d p ∈ C.chart.chart.target)
    (hz : C.chart.chart.symm (Completion.surfaceMap d p) ∈ H.change.source) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := G.surfaceCharts; letI := G.surfaceManifold
    ∀ v : TangentSpace (𝓡 2) p,
      mfderiv (𝓡 2) 𝓘(ℝ,Model 4)
        (fun q : Completion.Surface d => C'.chart.chart.symm (Completion.surfaceMap d q)) p v =
      fderiv ℝ H.change (C.chart.chart.symm (Completion.surfaceMap d p))
        (mfderiv (𝓡 2) 𝓘(ℝ,Model 4)
          (fun q : Completion.Surface d => C.chart.chart.symm (Completion.surfaceMap d q)) p v) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  intro v
  have he := actualAtlasTransition_surfaceCoordinates_germ E C C' H p hp hz
  have hd := he.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ,Model 4))
  have hc := (surfaceChartCoordinates_contMDiffAt G C.chart p hp).mdifferentiableAt (by simp)
  have hH := (H.smooth.contDiffAt (H.change.open_source.mem_nhds hz)).contMDiffAt
    |>.mdifferentiableAt (by simp)
  rw [mfderiv_comp p hH hc] at hd
  have hv := congrArg (fun L => L v) hd
  rw [mfderiv_eq_fderiv] at hv
  exact hv

#print axioms actualAtlasTransition_surfaceCoordinates_eq
#print axioms actualAtlasTransition_surfaceCoordinates_mfderiv

end KnotHolonomy.ContractRevision20261020.NativeAtlasSurfaceCoordinates
