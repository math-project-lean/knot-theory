import KnotHolonomy.P002I02.OriginalUniformizerTangent

/-! Density of the literal original off-axis sources. The original normal
uniformizer is radius preserving; no replacement by a polynomial cover is made.
The density statement applies to every open subset of the actual chart source,
in particular every actual overlap source. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.P002I02

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013

universe u v
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : ASDSectors.FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}

theorem originalNormalUniformizingCoordinates_normalProjection (nu : ℕ) (z : Model 4) :
    ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates nu z) =
      KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap nu
        (ASDGeometry.normalProjection z) := by
  ext i
  fin_cases i <;>
    simp [ASDGeometry.normalProjection, ASDGeometry.normalUniformizingCoordinates,
      ASDGeometry.normalInclusion, ASDGeometry.tangentialProjection,
      EuclideanSpace.inner_single_left]

theorem originalOffAxis_iff_normalProjection_ne_zero
    (C : ASDAdjoint.OrbifoldChart E nu omega) {z : Model 4} :
    z ∈ ASDAdjoint.OffAxisSource (G := G) nu C.chart ↔
      z ∈ ASDGeometry.uniformizingSource G nu C.chart ∧
        ASDGeometry.normalProjection z ≠ 0 := by
  constructor
  · intro hz
    exact ⟨hz.1, originalOffAxis_normalProjection_ne_zero E C ⟨z, hz⟩⟩
  · rintro ⟨hz, hn⟩
    refine ⟨hz, ?_⟩
    intro hsurface
    have hcoord := (C.chart.surface_iff
      (ASDGeometry.normalUniformizingCoordinates nu z) hz).1 hsurface
    have hzero : ASDGeometry.normalProjection
        (ASDGeometry.normalUniformizingCoordinates nu z) = 0 := by
      ext i
      fin_cases i <;> simp [ASDGeometry.normalProjection,
        EuclideanSpace.inner_single_left, hcoord.1, hcoord.2]
    rw [originalNormalUniformizingCoordinates_normalProjection] at hzero
    exact KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_ne_zero nu hn hzero

/-- The original normal projection has a proper kernel in the original model. -/
theorem originalNormalProjection_kernel_ne_top :
    LinearMap.ker ASDGeometry.normalProjection.toLinearMap ≠ ⊤ := by
  intro htop
  have h : ASDGeometry.normalProjection (EuclideanSpace.basisFun (Fin 4) ℝ 2) = 0 := by
    change EuclideanSpace.basisFun (Fin 4) ℝ 2 ∈
      LinearMap.ker ASDGeometry.normalProjection.toLinearMap
    rw [htop]
    trivial
  have he := congrArg (fun z : Model 2 => z 0) h
  norm_num [ASDGeometry.normalProjection] at he

theorem originalNormalProjection_nonzero_dense :
    Dense {z : Model 4 | ASDGeometry.normalProjection z ≠ 0} := by
  have hi : interior (LinearMap.ker ASDGeometry.normalProjection.toLinearMap : Set (Model 4)) =
      ∅ := by
    by_contra h
    exact originalNormalProjection_kernel_ne_top
      ((LinearMap.ker ASDGeometry.normalProjection.toLinearMap).eq_top_of_nonempty_interior'
        (Set.nonempty_iff_ne_empty.mpr h))
  exact interior_eq_empty_iff_dense_compl.mp hi

/-- Every open subset of the actual full source is approached by its original
off-axis points. This includes overlap sources without introducing a new cover. -/
theorem originalOpenSource_subset_closure_offAxis
    (C : ASDAdjoint.OrbifoldChart E nu omega) {U : Set (Model 4)}
    (hU : IsOpen U) (hsub : U ⊆ ASDGeometry.uniformizingSource G nu C.chart) :
    U ⊆ closure (U ∩ ASDAdjoint.OffAxisSource (G := G) nu C.chart) := by
  have heq : U ∩ {z : Model 4 | ASDGeometry.normalProjection z ≠ 0} =
      U ∩ ASDAdjoint.OffAxisSource (G := G) nu C.chart := by
    ext z
    rw [mem_inter_iff, mem_inter_iff, originalOffAxis_iff_normalProjection_ne_zero E C]
    exact ⟨fun h => ⟨h.1, hsub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [← heq]
  exact originalNormalProjection_nonzero_dense.open_subset_closure_inter hU

theorem originalFullSource_subset_closure_offAxis
    (C : ASDAdjoint.OrbifoldChart E nu omega) :
    ASDGeometry.uniformizingSource G nu C.chart ⊆
      closure (ASDAdjoint.OffAxisSource (G := G) nu C.chart) := by
  exact (originalOpenSource_subset_closure_offAxis E C C.uniformizing_open (fun _ h => h)).trans
    (closure_mono inter_subset_right)

theorem originalOverlapSource_subset_closure_offAxis
    (C C' : ASDAdjoint.OrbifoldChart E nu omega)
    (F : ASDAdjoint.OrbifoldTransition E C C') :
    F.change.source ⊆
      closure (F.change.source ∩ ASDAdjoint.OffAxisSource (G := G) nu C.chart) :=
  originalOpenSource_subset_closure_offAxis E C F.change.open_source F.source_subset

/-- Continuous original chart fields that agree off the actual surface agree
on the entire original cover source, including its axis. -/
theorem originalFullSource_eqOn_of_offAxis
    (C : ASDAdjoint.OrbifoldChart E nu omega)
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] {f g : Model 4 → Y}
    (hf : ContinuousOn f (ASDGeometry.uniformizingSource G nu C.chart))
    (hg : ContinuousOn g (ASDGeometry.uniformizingSource G nu C.chart))
    (h : EqOn f g (ASDAdjoint.OffAxisSource (G := G) nu C.chart)) :
    EqOn f g (ASDGeometry.uniformizingSource G nu C.chart) :=
  h.of_subset_closure hf hg (fun _ hz => hz.1)
    (originalFullSource_subset_closure_offAxis E C)

/-- Off-axis equality extends across the axis on the actual overlap, provided
the two original fields are continuous on that actual overlap. -/
theorem originalOverlapSource_eqOn_of_offAxis
    (C C' : ASDAdjoint.OrbifoldChart E nu omega)
    (F : ASDAdjoint.OrbifoldTransition E C C')
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] {f g : Model 4 → Y}
    (hf : ContinuousOn f F.change.source) (hg : ContinuousOn g F.change.source)
    (h : EqOn f g (F.change.source ∩ ASDAdjoint.OffAxisSource (G := G) nu C.chart)) :
    EqOn f g F.change.source :=
  h.of_subset_closure hf hg inter_subset_left
    (originalOverlapSource_subset_closure_offAxis E C C' F)

#print axioms originalOffAxis_iff_normalProjection_ne_zero
#print axioms originalNormalProjection_nonzero_dense
#print axioms originalFullSource_subset_closure_offAxis
#print axioms originalOverlapSource_subset_closure_offAxis
#print axioms originalFullSource_eqOn_of_offAxis
#print axioms originalOverlapSource_eqOn_of_offAxis

end KnotHolonomy.P002I02
