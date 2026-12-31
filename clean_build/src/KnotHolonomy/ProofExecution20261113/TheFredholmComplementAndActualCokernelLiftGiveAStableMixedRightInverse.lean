import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
import KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient
import KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm (RealForm)
open KnotHolonomy.Dots.Development.EuclideanDirac
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian
open scoped SchwartzMap LineDeriv
open scoped FourierTransform
open KnotHolonomy.ProofContracts20261013.AnalyticRegularity
open KnotHolonomy.ProofExecution20261020
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open TopologicalSpace

open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorHasItsActualCompactObservableStability
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicGeneratorsHaveTheirActualHigherCompactObservableJets
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryIntrinsicCylindersHaveTheirActualCountableDenseCatalogue
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryCompactTestsHaveTheirActualFirstPhysicalVariation
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryDenseCatalogueHasItsActualDominatingWeightedSeries
open KnotHolonomy.ProofExecution20261113.OriginalNativeFiniteBoundaryCatalogueHasItsActualGaugeCovariantGradient
open KnotHolonomy.FullContracts20261013.FloerGeometricContracts
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySignedAtomsAndFinitePerturbationsAreBanachSmooth
open KnotHolonomy.ProofExecution20261113.OriginalBoundarySobolevHasItsActualBanachModel
open KnotHolonomy.ProofExecution20261113.OriginalBoundaryHolonomyCatalogueHasItsActualBanachSmoothness
open KnotHolonomy.FullContracts20261013.FloerCriticalContracts
open KnotHolonomy.Dots.Development.HolonomyPerturbation

namespace KnotHolonomy.ProofExecution20261113.TheFredholmComplementAndActualCokernelLiftGiveAStableMixedRightInverse

universe u v

section
variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem cokernelDimension (A : X →L[ℝ] Y) (hA : A.IsFredholm) :
    FiniteDimensional ℝ A.rangeᗮ ∧
      Module.finrank ℝ A.rangeᗮ = Module.finrank ℝ (Y ⧸ A.range) := by
  let : CompleteSpace A.range := hA.isClosed_range.isComplete.completeSpace_coe
  let : FiniteDimensional ℝ (Y ⧸ A.range) := hA.finite_coker
  let q : (Y ⧸ A.range) ≃ₗ[ℝ] A.rangeᗮ :=
    A.range.quotientEquivOfIsCompl A.rangeᗮ A.range.isCompl_orthogonal
  exact ⟨FiniteDimensional.of_surjective q.toLinearMap q.surjective, q.finrank_eq.symm⟩

/-- A cokernel lift supplies the second coordinate of the restricted isomorphism.
Subtracting its image leaves a range vector, with a unique preimage orthogonal
to the connection kernel. -/
private theorem restrictedMixedEquivalence [CompleteSpace X]
    (D : X × Perturbation →L[ℝ] Y) :
    let A := D.comp (ContinuousLinearMap.inl ℝ X Perturbation)
    let B := D.comp (ContinuousLinearMap.inr ℝ X Perturbation)
    let C := A.rangeᗮ
    let W := A.kerᗮ
    A.IsFredholm →
    ∀ T : C →L[ℝ] Perturbation, (∀ z : C, C.orthogonalProjectionOnto (B (T z)) = z) →
    ∃ e : (W × C) ≃L[ℝ] Y,
      (∀ a : W × C, e a = D ((a.1 : X), T a.2)) ∧
      (∀ y, (e.symm y).2 = C.orthogonalProjectionOnto y) := by
  intro A B C W hFred T hLift
  let : CompleteSpace A.ker := A.isClosed_ker.isComplete.completeSpace_coe
  let : CompleteSpace A.range := hFred.isClosed_range.isComplete.completeSpace_coe
  let projection := C.orthogonalProjectionOnto
  let coordinates : (W × C) →L[ℝ] X × Perturbation :=
    (W.subtypeL.comp (ContinuousLinearMap.fst ℝ W C)).prod
      (T.comp (ContinuousLinearMap.snd ℝ W C))
  let mixed := D.comp coordinates
  have coordinate_formula (a : W × C) :
      mixed a = D ((a.1 : X), T a.2) := rfl
  have split_formula (x : X) (p : Perturbation) :
      D (x, p) = A x + B p := by
    change D (x, p) = D (x, 0) + D (0, p)
    rw [← map_add]
    simp
  have mixed_formula (a : W × C) :
      mixed a = A (a.1 : X) + B (T a.2) :=
    (coordinate_formula a).trans (split_formula _ _)
  have range_proj_zero (x : X) : projection (A x) = 0 :=
    A.range.orthogonalProjectionOnto_orthogonal_apply_eq_zero
      (show A x ∈ A.range from ⟨x, rfl⟩)
  have project_mixed (a : W × C) : projection (mixed a) = a.2 := by
    rw [mixed_formula, map_add, range_proj_zero, zero_add, hLift]
  have injective : Function.Injective mixed := by
    intro a b hab
    have hsecond : a.2 = b.2 :=
      (project_mixed a).symm.trans ((congrArg projection hab).trans (project_mixed b))
    have himage : A (a.1 : X) = A (b.1 : X) := by
      rw [mixed_formula, mixed_formula, hsecond] at hab
      exact add_right_cancel hab
    have hker : ((a.1 : X) - (b.1 : X)) ∈ A.ker := by
      change A ((a.1 : X) - (b.1 : X)) = 0
      rw [map_sub, himage, sub_self]
    have horth : ((a.1 : X) - (b.1 : X)) ∈ A.kerᗮ :=
      W.sub_mem a.1.property b.1.property
    have hzero : (a.1 : X) - (b.1 : X) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      exact (A.ker.mem_orthogonal _).mp horth _ hker
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hzero)) hsecond
  have surjective : Function.Surjective mixed := by
    intro y
    let z := projection y
    let residual := y - B (T z)
    have hresidual : projection residual = 0 := by
      change projection (y - B (T z)) = 0
      rw [map_sub, hLift]
      exact sub_self z
    have hproj : A.rangeᗮ.starProjection residual = 0 :=
      congrArg (fun z : C => (z : Y)) hresidual
    have hfixed : residual = A.range.starProjection residual := by
      rw [A.range.starProjection_orthogonal_val] at hproj
      exact sub_eq_zero.mp hproj
    have hmem : residual ∈ A.range := by
      rw [hfixed]
      exact A.range.starProjection_apply_mem residual
    obtain ⟨x, hx⟩ := hmem
    let w : W := ⟨x - A.ker.starProjection x, A.ker.sub_starProjection_mem_orthogonal x⟩
    have hk : A (A.ker.starProjection x) = 0 := A.ker.starProjection_apply_mem x
    have hw : A (w : X) = residual := by
      change A (x - A.ker.starProjection x) = residual
      rw [map_sub, hk, sub_zero]
      exact hx
    refine ⟨(w, z), ?_⟩
    rw [mixed_formula]
    change A (w : X) + B (T z) = y
    rw [hw]
    exact sub_add_cancel y (B (T z))
  let e : (W × C) ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective mixed
    (LinearMap.ker_eq_bot.mpr injective) (LinearMap.range_eq_top.mpr surjective)
  refine ⟨e, coordinate_formula, ?_⟩
  intro y
  have h : mixed (e.symm y) = y := e.apply_symm_apply y
  calc
    (e.symm y).2 = projection (mixed (e.symm y)) := (project_mixed _).symm
    _ = projection y := congrArg projection h

private theorem rightInverseFromEquivalence
    (D : X × Perturbation →L[ℝ] Y) :
    let A := D.comp (ContinuousLinearMap.inl ℝ X Perturbation)
    let W := A.kerᗮ
    let C := A.rangeᗮ
    ∀ (T : C →L[ℝ] Perturbation) (e : (W × C) ≃L[ℝ] Y),
      (∀ a : W × C, e a = D ((a.1 : X), T a.2)) →
      (∀ y, (e.symm y).2 = C.orthogonalProjectionOnto y) →
    ∃ U : Y →L[ℝ] X × Perturbation,
      (∀ y, U y = (((e.symm y).1 : X), T (C.orthogonalProjectionOnto y))) ∧
      D.comp U = ContinuousLinearMap.id ℝ Y ∧ Function.Surjective D ∧
      (∀ y, (U y).1 ∈ W ∧ (U y).2 ∈ T.range) := by
  intro A W C T e hForward hSecond
  let first : Y →L[ℝ] X := W.subtypeL.comp
    ((ContinuousLinearMap.fst ℝ W C).comp e.symm.toContinuousLinearMap)
  let second : Y →L[ℝ] Perturbation := T.comp C.orthogonalProjectionOnto
  let U := first.prod second
  have hU (y : Y) :
      U y = (((e.symm y).1 : X), T (C.orthogonalProjectionOnto y)) := rfl
  have hRight : D.comp U = ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro y
    change D (U y) = y
    rw [hU, ← hSecond y, ← hForward (e.symm y)]
    exact e.apply_symm_apply y
  have hSurj : Function.Surjective D := by
    intro y
    exact ⟨U y, congrArg (fun L : Y →L[ℝ] Y => L y) hRight⟩
  refine ⟨U, hU, hRight, hSurj, ?_⟩
  intro y
  rw [hU]
  exact ⟨(e.symm y).1.property, ⟨C.orthogonalProjectionOnto y, rfl⟩⟩

end

/-- Invert the perturbed endomorphism on the target so that the correction
still takes its values in the original two coordinate submodules. -/
private theorem stableRightInverse
    {E : Type u} {Y : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (D : E →L[ℝ] Y) (U : Y →L[ℝ] E) (inCoordinates : E → Prop)
    (hRight : D.comp U = ContinuousLinearMap.id ℝ Y)
    (hCoordinates : ∀ y, inCoordinates (U y)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : E →L[ℝ] Y, ‖F - D‖ < δ →
      ∃ R : Y →L[ℝ] E,
        F.comp R = ContinuousLinearMap.id ℝ Y ∧ Function.Surjective F ∧
        ‖R‖ ≤ 2 * ‖U‖ ∧ ∀ y, inCoordinates (R y) := by
  let radius := 2 * (‖U‖ + 1)
  have hU_nonneg : 0 ≤ ‖U‖ := U.opNorm_nonneg
  have hradius : 0 < radius := by
    exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos hU_nonneg zero_lt_one)
  refine ⟨1 / radius, div_pos zero_lt_one hradius, ?_⟩
  intro F hF
  have hsmallProduct : ‖F - D‖ * (‖U‖ + 1) < (1 / 2 : ℝ) := by
    have h := (lt_div_iff₀ hradius).mp hF
    change ‖F - D‖ * (2 * (‖U‖ + 1)) < 1 at h
    linarith only [h]
  have hcomp : F.comp U - ContinuousLinearMap.id ℝ Y = (F - D).comp U := by
    rw [← hRight]
    apply ContinuousLinearMap.ext
    intro y
    rfl
  let t : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y - F.comp U
  have ht : ‖t‖ ≤ (1 / 2 : ℝ) := by
    calc
      ‖t‖ = ‖(F - D).comp U‖ := by
        change ‖ContinuousLinearMap.id ℝ Y - F.comp U‖ = _
        rw [norm_sub_rev, hcomp]
      _ ≤ ‖F - D‖ * ‖U‖ := (F - D).opNorm_comp_le U
      _ ≤ ‖F - D‖ * (‖U‖ + 1) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (F - D).opNorm_nonneg
      _ ≤ 1 / 2 := hsmallProduct.le
  have hunit : ‖t‖ < 1 := ht.trans_lt (by norm_num)
  let unit : (Y →L[ℝ] Y)ˣ := Units.oneSub t hunit
  let inverse : Y →L[ℝ] Y := ↑(unit⁻¹)
  have hforward : (↑unit : Y →L[ℝ] Y) = F.comp U := by
    dsimp [unit, t, Units.oneSub]
    rw [ContinuousLinearMap.one_def]
    exact sub_sub_cancel _ _
  have hinverseRight : (F.comp U) * inverse = 1 := by
    rw [← hforward]
    exact unit.mul_inv
  have hinverseBound : ‖inverse‖ ≤ 2 := by
    have hsum : inverse = ∑' n : ℕ, t ^ n := rfl
    have hseries := tsum_geometric_le_of_norm_lt_one t hunit
    have hdenom : (1 / 2 : ℝ) ≤ 1 - ‖t‖ := by linarith only [ht]
    have hinv : (1 - ‖t‖)⁻¹ ≤ 2 := by
      have h := one_div_le_one_div_of_le (a := (1 / 2 : ℝ)) (b := 1 - ‖t‖)
        (by norm_num) hdenom
      norm_num at h ⊢
      simpa only [one_div] using h
    have hone : ‖(1 : Y →L[ℝ] Y)‖ ≤ 1 := by
      rw [ContinuousLinearMap.one_def]
      exact ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Y)
    rw [hsum]
    linarith only [hseries, hinv, hone]
  let R := U.comp inverse
  have hFR : F.comp R = ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro y
    change F (U (inverse y)) = y
    have hy := congrArg (fun M : Y →L[ℝ] Y => M y) hinverseRight
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using hy
  have hSurj : Function.Surjective F := by
    intro y
    exact ⟨R y, congrArg (fun M : Y →L[ℝ] Y => M y) hFR⟩
  have hBound : ‖R‖ ≤ 2 * ‖U‖ := by
    calc
      ‖R‖ ≤ ‖U‖ * ‖inverse‖ := U.opNorm_comp_le inverse
      _ ≤ ‖U‖ * 2 := mul_le_mul_of_nonneg_left hinverseBound hU_nonneg
      _ = 2 * ‖U‖ := mul_comm _ _
  exact ⟨R, hFR, hSurj, hBound, fun y => hCoordinates (inverse y)⟩

theorem the_actual_fredholm_orthogonal_complement_and_a_cokernel_lift_split_the_mixed_derivative_stably :
  ∀ (X₁ : Type u) [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
      (Y₁ : Type v) [NormedAddCommGroup Y₁] [InnerProductSpace ℝ Y₁] [CompleteSpace Y₁]
      (D₁ : X₁ × Perturbation →L[ℝ] Y₁),
      let A₁ := D₁.comp (ContinuousLinearMap.inl ℝ X₁ Perturbation)
      let B₁ := D₁.comp (ContinuousLinearMap.inr ℝ X₁ Perturbation)
      let Ck := A₁.rangeᗮ
      A₁.IsFredholm →
      FiniteDimensional ℝ Ck ∧
      Module.finrank ℝ Ck = Module.finrank ℝ (Y₁ ⧸ A₁.range) ∧
      ∀ T : Ck →L[ℝ] Perturbation, (∀ z : Ck, Ck.orthogonalProjectionOnto (B₁ (T z)) = z) →
      let W₁ := A₁.kerᗮ
      ∃ (e : (W₁ × Ck) ≃L[ℝ] Y₁) (U₁ : Y₁ →L[ℝ] X₁ × Perturbation),
        (∀ a : W₁ × Ck, e a = D₁ ((a.1 : X₁), T a.2)) ∧
        (∀ y, (e.symm y).2 = Ck.orthogonalProjectionOnto y) ∧
        (∀ y, U₁ y = (((e.symm y).1 : X₁), T (Ck.orthogonalProjectionOnto y))) ∧
        D₁.comp U₁ = ContinuousLinearMap.id ℝ Y₁ ∧ Function.Surjective D₁ ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ D₂ : X₁ × Perturbation →L[ℝ] Y₁, ‖D₂ - D₁‖ < δ →
          ∃ U₂ : Y₁ →L[ℝ] X₁ × Perturbation,
            D₂.comp U₂ = ContinuousLinearMap.id ℝ Y₁ ∧ Function.Surjective D₂ ∧
            ‖U₂‖ ≤ 2 * ‖U₁‖ ∧ ∀ y, (U₂ y).1 ∈ W₁ ∧ (U₂ y).2 ∈ T.range := by
  intro X₁ instX innerX completeX Y₁ instY innerY completeY D₁ A₁ B₁ Ck hFred
  have hDimension := cokernelDimension A₁ hFred
  refine ⟨hDimension.1, hDimension.2, ?_⟩
  intro T hLift W₁
  refine Exists.elim (restrictedMixedEquivalence D₁ hFred T hLift) ?_
  intro e he
  refine Exists.elim (rightInverseFromEquivalence D₁ T e he.1 he.2) ?_
  intro U₁ hU
  refine ⟨e, U₁, he.1, he.2, hU.1, hU.2.1, hU.2.2.1, ?_⟩
  exact stableRightInverse D₁ U₁ (fun a => a.1 ∈ W₁ ∧ a.2 ∈ T.range) hU.2.1 hU.2.2.2

end KnotHolonomy.ProofExecution20261113.TheFredholmComplementAndActualCokernelLiftGiveAStableMixedRightInverse
