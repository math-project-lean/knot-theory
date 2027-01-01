import KnotHolonomy.ContractRevision20261125.P003.BoundaryActualFullLift

/-! Genuine overlaps of the actual lifted native charts. The original
OrbifoldTransition is composed with the proved original full lifts and their
smooth inverses. The result preserves the literal original native covering
map and hence the original end time. Completeness retains all deck preimages.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryFullLiftOverlap
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotNormalTwoFrame
open BoundaryNativeEndChart BoundaryNativeEndFullChart BoundaryActualNormalIsometry
open BoundaryFullNativeCover BoundaryActualFullLift

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable {n : ℕ} {omega : ℝ} {side : Bool} {b b' : normalBase}
variable {E : ASDSectors.FramedSU2Bundle.{u} d G}
variable {C C' : ASDAdjoint.OrbifoldChart E n omega}

theorem fullEndTubePoint_injective (G : Completion.Geometry d) (side : Bool)
    {p q : fullEndSource}
    (hp : p.1 ∈ BoundaryFullCore.fullDomain (ASDGeometry.endKnot (K := K) side))
    (hq : q.1 ∈ BoundaryFullCore.fullDomain (ASDGeometry.endKnot (K := K) side))
    (he : fullEndTubePoint (d := d) side p = fullEndTubePoint (d := d) side q) : p = q := by
  let ambientCharts := G.ambientCharts
  exact (fullEndDiffeomorph G side).toPartialEquiv.injOn
    ((fullEndDiffeomorph_mem_source G side p).2 hp)
    ((fullEndDiffeomorph_mem_source G side q).2 hq) he

theorem fullNativeCover_mem_native (n : ℕ) (Y : Representative) {p : fullEndSource}
    (hp : p.1 ∈ BoundaryFullCore.fullDomain Y) :
    (fullNativeCover n p).1 ∈ BoundaryFullCore.fullDomain Y := by
  change ‖coverMap n p.1.2‖ < KnotHolonomy.Family.KnotTubularNeighborhood.tubeRadius Y
  rw [coverMap_norm]
  exact hp

def transitionDiffeomorph (T : ASDAdjoint.OrbifoldTransition E C C') :
    PartialDiffeomorph 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) (Model 4) (Model 4) ∞ where
  toPartialEquiv := T.change.toPartialEquiv
  open_source := T.change.open_source
  open_target := T.change.open_target
  contMDiffOn_toFun := T.smooth.contMDiffOn
  contMDiffOn_invFun := T.smooth_inverse.contMDiffOn

def fullOverlap (H : FullLift G C.chart side n b) (H' : FullLift G C'.chart side n b')
    (T : ASDAdjoint.OrbifoldTransition E C C') :
    PartialDiffeomorph fullEndModel fullEndModel fullEndSource fullEndSource ∞ :=
  (H.chart.trans (transitionDiffeomorph T)).trans H'.chart.symm

@[simp] theorem fullOverlap_apply (H : FullLift G C.chart side n b)
    (H' : FullLift G C'.chart side n b') (T : ASDAdjoint.OrbifoldTransition E C C')
    (p : fullEndSource) :
    fullOverlap H H' T p = H'.chart.symm (T.change (H.chart p)) := rfl

theorem fullOverlap_mem_source (H : FullLift G C.chart side n b)
    (H' : FullLift G C'.chart side n b') (T : ASDAdjoint.OrbifoldTransition E C C')
    (p : fullEndSource) :
    p ∈ (fullOverlap H H' T).source ↔ p ∈ H.chart.source ∧
      H.chart p ∈ T.change.source ∧ T.change (H.chart p) ∈ H'.chart.target := by
  change ((p ∈ H.chart.source ∧ H.chart p ∈ T.change.source) ∧
      T.change (H.chart p) ∈ H'.chart.target) ↔ _
  exact and_assoc

theorem fullOverlap_mem_target_chart (H : FullLift G C.chart side n b)
    (H' : FullLift G C'.chart side n b') (T : ASDAdjoint.OrbifoldTransition E C C')
    {p : fullEndSource} (hp : p ∈ (fullOverlap H H' T).source) :
    fullOverlap H H' T p ∈ H'.chart.source :=
  H'.chart.map_target ((fullOverlap_mem_source H H' T p).1 hp).2.2

theorem fullOverlap_chart_equation (H : FullLift G C.chart side n b)
    (H' : FullLift G C'.chart side n b') (T : ASDAdjoint.OrbifoldTransition E C C')
    {p : fullEndSource} (hp : p ∈ (fullOverlap H H' T).source) :
    H'.chart (fullOverlap H H' T p) = T.change (H.chart p) :=
  H'.chart.right_inv ((fullOverlap_mem_source H H' T p).1 hp).2.2

theorem fullOverlap_cover (H : FullLift G C.chart side n b)
    (H' : FullLift G C'.chart side n b') (T : ASDAdjoint.OrbifoldTransition E C C')
    {p : fullEndSource} (hp : p ∈ (fullOverlap H H' T).source) :
    fullNativeCover n (fullOverlap H H' T p) = fullNativeCover n p := by
  have hs := (fullOverlap_mem_source H H' T p).1 hp
  have ht := fullOverlap_mem_target_chart H H' T hp
  apply fullEndTubePoint_injective G side
    (fullNativeCover_mem_native n _ (H'.source_native _ ht))
    (fullNativeCover_mem_native n _ (H.source_native _ hs.1))
  calc
    fullEndTubePoint (d := d) side (fullNativeCover n (fullOverlap H H' T p)) =
        ASDGeometry.uniformizingMap G n C'.chart (H'.chart (fullOverlap H H' T p)) :=
      (H'.physical_square _ ht).symm
    _ = ASDGeometry.uniformizingMap G n C'.chart (T.change (H.chart p)) :=
      congrArg _ (fullOverlap_chart_equation H H' T hp)
    _ = ASDGeometry.uniformizingMap G n C.chart (H.chart p) := T.base_agreement _ hs.2.1
    _ = fullEndTubePoint (d := d) side (fullNativeCover n p) := H.physical_square _ hs.1

theorem fullOverlap_time (H : FullLift G C.chart side n b)
    (H' : FullLift G C'.chart side n b') (T : ASDAdjoint.OrbifoldTransition E C C')
    {p : fullEndSource} (hp : p ∈ (fullOverlap H H' T).source) :
    (fullOverlap H H' T p).2 = p.2 := by
  have h := congrArg (fun q : fullEndSource => q.2) (fullOverlap_cover H H' T hp)
  exact h

theorem fullOverlap_inverse_time (H : FullLift G C.chart side n b)
    (H' : FullLift G C'.chart side n b') (T : ASDAdjoint.OrbifoldTransition E C C')
    {p : fullEndSource} (hp : p ∈ (fullOverlap H H' T).target) :
    ((fullOverlap H H' T).symm p).2 = p.2 := by
  let F := fullOverlap H H' T
  have hs : F.symm p ∈ F.source := F.map_target hp
  have he := fullOverlap_time H H' T hs
  have hi : F (F.symm p) = p := F.right_inv hp
  change (F (F.symm p)).2 = (F.symm p).2 at he
  rw [hi] at he
  exact he.symm

/-- Completeness for arbitrary p and q over the same physical point, retaining
all deck preimages, follows from this same original S.atlas.overlap field. -/
theorem actual_full_overlap_exists (S : ASDSetup.Raw.{u} d n omega)
    (s s' : Completion.Surface d) (side : Bool) {b b' : normalBase}
    (H : FullLift S.completion (S.atlas.charts s).chart side n b)
    (H' : FullLift S.completion (S.atlas.charts s').chart side n b')
    {p q : fullEndSource} (hp : p ∈ H.chart.source) (hq : q ∈ H'.chart.source)
    (hbase : fullEndTubePoint (d := d) side (fullNativeCover n p) =
      fullEndTubePoint (d := d) side (fullNativeCover n q)) :
    ∃ T : ASDAdjoint.OrbifoldTransition S.bundle (S.atlas.charts s) (S.atlas.charts s'),
      p ∈ (fullOverlap H H' T).source ∧ fullOverlap H H' T p = q := by
  have hproj : ASDGeometry.uniformizingMap S.completion n (S.atlas.charts s).chart (H.chart p) =
      ASDGeometry.uniformizingMap S.completion n (S.atlas.charts s').chart (H'.chart q) :=
    (H.physical_square p hp).trans (hbase.trans (H'.physical_square q hq).symm)
  obtain ⟨T,hT,hTe⟩ := S.atlas.overlap s s' (H.chart p) (H'.chart q)
    (H.target_uniform (H.chart.map_source hp))
    (H'.target_uniform (H'.chart.map_source hq)) hproj
  refine ⟨T,(fullOverlap_mem_source H H' T p).2 ⟨hp,hT,?_⟩,?_⟩
  · rw [hTe]
    exact H'.chart.map_source hq
  · rw [fullOverlap_apply,hTe]
    exact H'.chart.left_inv hq

#print axioms fullOverlap_cover
#print axioms fullOverlap_time
#print axioms actual_full_overlap_exists

end KnotHolonomy.ContractRevision20261125.P003.BoundaryFullLiftOverlap
