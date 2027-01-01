import KnotHolonomy.ContractRevision20261030.ActualNormalPhysicalGreen
import KnotHolonomy.ContractRevision20261030.ActualNormalAxisGreenPatch
import KnotHolonomy.ContractRevision20261030.ActualAmbientEndTail

/-! An actual ambient Green neighborhood at an original surface point
in the completed end.  Geometry chooses the neighborhood before both
maximal graph pairs and the same temporal cutoff. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualNormalAmbientGreen
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeEndParameterGeometry NativeFredholm NativeAxisCurvatureUniqueness NativeRiemannianParameterGram
open KnotHolonomy.ContractRevision20261021.OrbifoldScalarPartition
open KnotHolonomy.ContractRevision20261029.ActualSupportedEndSuspension
open KnotHolonomy.ContractRevision20261030
open ActualNormalOrbifoldScalarTest ActualNormalAxisGreenPatch ActualNormalPhysicalGreen
open ActualAmbientEndTail ActualBoundaryPhysicalGreenCurrent

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
  (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)

local instance : MeasurableSpace (Complement S.completion) := borel (Complement S.completion)
local instance : BorelSpace (Complement S.completion) := ⟨rfl⟩

theorem exists_actualNormalTwoMaximal_ambientGreen
    (s : Completion.Surface disk)
    (hsTail : Completion.surfaceMap disk s ∈ actualAmbientEndTail S.completion side) :
    ∃ W : Set (Completion.Ambient disk), IsOpen W ∧ Completion.surfaceMap disk s ∈ W ∧
      ∀ (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        (v,y) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        ∀ f : Completion.Ambient disk → ℝ,
          AmbientOrbifoldSmooth S.bundle S.atlas f → HasCompactSupport f → tsupport f ⊆ W →
          Integrable (fun q => f q.val *
            actualBoundaryPhysicalGreenDifference S circle0 side anchor u w v y chi chiTime chi chiTime q)
            S.measure ∧
          Integrable (actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi
            (fun q => f q.val)) S.measure ∧
          (∫ q, f q.val *
            actualBoundaryPhysicalGreenDifference S circle0 side anchor u w v y chi chiTime chi chiTime q
              ∂S.measure) =
            -(∫ q, actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi
              (fun q => f q.val) q ∂S.measure) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let C := (S.atlas.charts s).chart
  let p := Completion.surfaceMap disk s
  have hpC : p ∈ C.chart.target := by
    dsimp only [C,p]
    rw [hS.atlasReduction.1 s]
    exact hS.metric.2.1.1 s
  let z0 := C.chart.symm p
  have hzC : z0 ∈ C.chart.source := C.chart.map_target hpC
  have hcz : C.chart z0 = p := C.chart.right_inv hpC
  have haxis : normalProjection z0 = 0 := by
    apply (normalProjection_eq_zero_iff z0).mpr
    apply (C.surface_iff z0 hzC).mp
    rw [hcz]
    exact ⟨s,rfl⟩
  have hfix := normalUniformizingCoordinates_eq_self_of_axis nu z0 haxis
  let U : Set (Model 4) := normalUniformizingCoordinates nu ⁻¹'
    (C.chart.source ∩ C.chart ⁻¹' actualAmbientEndTail S.completion side)
  have hU : IsOpen U :=
    (C.chart.isOpen_inter_preimage (actualAmbientEndTail_isOpen S.completion side)).preimage
      (normalUniformizingCoordinates_continuous nu)
  have hUc : U ⊆ uniformizingSource S.completion nu C := fun _ hz => hz.1
  have hzU : z0 ∈ U := by
    change normalUniformizingCoordinates nu z0 ∈ C.chart.source ∧
      C.chart (normalUniformizingCoordinates nu z0) ∈ actualAmbientEndTail S.completion side
    rw [hfix,hcz]
    exact ⟨hzC,hsTail⟩
  have hUtail : ∀ z : OffAxisSource (G := S.completion) nu C,
      z.val ∈ U → coverPoint nu C z ∈ actualPhysicalTailSet S side := by
    intro z hz
    apply (mem_actualAmbientEndTail_iff S side (coverPoint nu C z)).mp
    exact hz.2
  obtain ⟨V,hV,hzV,hVU,hall⟩ := exists_actualNormalTwoMaximal_physicalGreen S hS circle0 side anchor
    s z0 U hU hUc hUtail hzU
  obtain ⟨W,hW,hzW,hWc,hWV⟩ := exists_actualNormalAxisAmbientPatch S.completion nu C z0
    (hUc hzU) haxis V hV hzV
  have hpW : p ∈ W := by
    change C.chart (normalUniformizingCoordinates nu z0) ∈ W at hzW
    simpa only [hfix,hcz] using hzW
  refine ⟨W,hW,hpW,?_⟩
  intro u w v y chi chiTime hchi hchiTime hcchi huw hvy hschi f hf hcf hsf
  apply hall u w v y chi chiTime hchi hchiTime hcchi huw hvy hschi f hf hcf
    (hsf.trans hWc)
  exact actualNormalOrbifoldScalarTest_support_patch S s V W hWc hWV f hcf hsf

#print axioms exists_actualNormalTwoMaximal_ambientGreen
end KnotHolonomy.ContractRevision20261030.ActualNormalAmbientGreen
end
