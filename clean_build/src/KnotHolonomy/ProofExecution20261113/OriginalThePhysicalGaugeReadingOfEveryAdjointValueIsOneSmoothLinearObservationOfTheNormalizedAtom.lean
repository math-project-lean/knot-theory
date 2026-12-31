import KnotHolonomy.ProofExecution20261113.OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange

open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd the_original_adjoint_rows_read_the_same_unitary_matrix)
open private inverse_change_smooth from
  KnotHolonomy.ProofExecution20261113.OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
set_option maxHeartbeats 234000000
set_option maxRecDepth 92000
set_option synthInstance.maxHeartbeats 2900000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalGaugeReadingOfEveryAdjointValueIsOneSmoothLinearObservationOfTheNormalizedAtom

universe u

/-- Split the real inclusion once, before choosing a point or a frame.
Only the values on the adjoint subspace are prescribed. -/
private theorem split_actual_matrix_reading :
    ∃ A : Matrix2 →L[ℝ] V, ∀ x : V, A (matrixRead x) = x := by
  classical
  let R := ASDAdjoint.AdjointFiber.endInclusion ASDSectors.SU2Model
  let entry := fun (i j : Fin 2) (A : ASDAdjoint.EndModel) =>
    A (EuclideanSpace.basisFun (Fin 2) ℂ j) i
  let T : V →ₗ[ℝ] Matrix2 :=
    { toFun := matrixRead
      map_add' := by
        intro x y
        funext i j
        exact congrArg (entry i j) (map_add R x y)
      map_smul' := by
        intro r x
        funext i j
        exact congrArg (entry i j) (map_smul R r x) }
  have hT : Function.Injective T :=
    the_original_adjoint_rows_read_the_same_unitary_matrix.1
  have hker : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.mpr hT
  obtain ⟨A, hA⟩ := T.exists_leftInverse_of_injective hker
  refine ⟨A.toContinuousLinearMap, ?_⟩
  intro x
  change (A.comp T) x = x
  rw [hA]
  rfl

/-- The inverse frame change is an isometry, so the one norm of the splitting
controls the entire field of observations, even on a noncompact window. -/
private theorem inverse_observation_on_window
    (D : Set E4)
    (σ : E4 → V ≃ₗᵢ[ℝ] V)
    (hσ : ContDiffOn ℝ ∞
      (fun z => (σ z).toContinuousLinearEquiv.toContinuousLinearMap) D)
    (A : Matrix2 →L[ℝ] V)
    (hA : ∀ x : V, A (matrixRead x) = x) :
    ∃ J₀ : E4 → Matrix2 →L[ℝ] V,
      ContDiffOn ℝ ∞ J₀ D ∧
      (∀ z, ‖J₀ z‖ ≤ ‖A‖) ∧
      ∀ z (x : V), J₀ z (matrixRead (σ z x)) = x := by
  let H : E4 → V →L[ℝ] V :=
    fun z => (σ z).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let J₀ : E4 → Matrix2 →L[ℝ] V := fun z => (H z).comp A
  have hH : ContDiffOn ℝ ∞ H D :=
    inverse_change_smooth D σ hσ
  have hconst : ContDiffOn ℝ ∞ (fun _ : E4 => A) D :=
    contDiffOn_const
  have hsmooth : ContDiffOn ℝ ∞ J₀ D :=
    hH.clm_comp hconst
  have heval (z : E4) (X : Matrix2) :
      J₀ z X = (σ z).symm (A X) := rfl
  have hnorm (z : E4) : ‖J₀ z‖ ≤ ‖A‖ := by
    apply (J₀ z).opNorm_le_bound (norm_nonneg A)
    intro X
    calc
      ‖J₀ z X‖ = ‖(σ z).symm (A X)‖ := by rw [heval]
      _ = ‖A X‖ := (σ z).symm.norm_map _
      _ ≤ ‖A‖ * ‖X‖ := A.le_opNorm X
  refine ⟨J₀, hsmooth, hnorm, ?_⟩
  intro z x
  rw [heval, hA, LinearIsometryEquiv.symm_apply_apply]

/-- For the chosen frame, transport multiplication in both directions.
The two changes cancel by the two unitary identities. -/
private theorem transport_matrix_products
    (M : Matrix2)
    (hM : M * star M = 1)
    (hS : star M * M = 1) :
    let push := fun X : Matrix2 => M * X * star M
    let pull := fun X : Matrix2 => star M * X * M
    (∀ X, push (pull X) = X) ∧
    (∀ X, pull (push X) = X) ∧
    ∀ X Y, pull (X * Y) = pull X * pull Y := by
  intro push pull
  refine ⟨?_, ?_, ?_⟩
  · intro X
    change M * (star M * X * M) * star M = X
    calc
      _ = (M * star M) * X * (M * star M) := by simp only [mul_assoc]
      _ = X := by rw [hM, one_mul, mul_one]
  · intro X
    change star M * (M * X * star M) * M = X
    calc
      _ = (star M * M) * X * (star M * M) := by simp only [mul_assoc]
      _ = X := by rw [hS, one_mul, mul_one]
  · intro X Y
    change star M * (X * Y) * M = (star M * X * M) * (star M * Y * M)
    calc
      _ = star M * X * (M * star M) * Y * M := by
        rw [hM, mul_one]
        simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

/-- Pull the gauged normalized matrix into the chosen physical frame.
The inverse factor uses the star of the very same gauge. -/
private theorem transport_actual_adjoint_action
    (σ : V ≃ₗᵢ[ℝ] V)
    (M : Matrix2)
    (hM : M * star M = 1)
    (hS : star M * M = 1)
    (hσ : ∀ x : V, matrixRead (σ x) = M * matrixRead x * star M)
    (u₀ g : SU2)
    (hg : (g : Matrix2) = M * (u₀ : Matrix2) * star M)
    (x : V) :
    (g : Matrix2) * matrixRead (σ x) * ((g⁻¹ : SU2) : Matrix2) =
      matrixRead (σ (actualAd u₀ x)) := by
  let push := fun X : Matrix2 => M * X * star M
  let pull := fun X : Matrix2 => star M * X * M
  obtain ⟨hpush, hpull, hmul⟩ := transport_matrix_products M hM hS
  have hinj : Function.Injective pull :=
    Function.LeftInverse.injective (show Function.LeftInverse push pull from hpush)
  have hread (v : V) : pull (matrixRead (σ v)) = matrixRead v := by
    rw [hσ]
    exact hpull (matrixRead v)
  have hforward : pull (g : Matrix2) = (u₀ : Matrix2) := by
    rw [hg]
    exact hpull (u₀ : Matrix2)
  have hbackward : pull ((g⁻¹ : SU2) : Matrix2) = ((u₀⁻¹ : SU2) : Matrix2) := by
    change pull (star (g : Matrix2)) = star (u₀ : Matrix2)
    rw [hg, star_mul, star_mul, star_star, ← mul_assoc]
    exact hpull (star (u₀ : Matrix2))
  have had :
      matrixRead (actualAd u₀ x) =
        (u₀ : Matrix2) * matrixRead x * ((u₀⁻¹ : SU2) : Matrix2) :=
    the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.2.2 u₀ x
  have hproduct (X Y : Matrix2) : pull (X * Y) = pull X * pull Y :=
    hmul X Y
  apply hinj
  rw [hproduct, hproduct, hforward, hbackward, hread, hread, had]

/-- The target projection is allowed to vary on the smaller coordinate sheet. -/
private theorem project_observation_on_sheet
    (D : Set E4)
    (J₀ : E4 → Matrix2 →L[ℝ] V)
    (C₀ : ℝ)
    (hJ : ContDiffOn ℝ ∞ J₀ D)
    (hbound : ∀ z ∈ D, ‖J₀ z‖ ≤ C₀)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ω : Set E4) (d : E4 → E4) (L : E4 → V →L[ℝ] F)
    (hd : MapsTo d Ω D)
    (hs : ContDiffOn ℝ ∞ d Ω)
    (hL : ContDiffOn ℝ ∞ L Ω) :
    ContDiffOn ℝ ∞ (fun z => (L z).comp (J₀ (d z))) Ω ∧
    ∀ z ∈ Ω, ‖(L z).comp (J₀ (d z))‖ ≤ ‖L z‖ * C₀ := by
  have hrestrict : ContDiffOn ℝ ∞ (fun z => J₀ (d z)) Ω :=
    hJ.comp hs hd
  refine ⟨hL.clm_comp hrestrict, ?_⟩
  intro z hz
  have hpoint : ‖J₀ (d z)‖ ≤ C₀ := hbound (d z) (hd hz)
  calc
    ‖(L z).comp (J₀ (d z))‖ ≤ ‖L z‖ * ‖J₀ (d z)‖ :=
      (L z).opNorm_comp_le _
    _ ≤ ‖L z‖ * C₀ := mul_le_mul_of_nonneg_left hpoint (L z).opNorm_nonneg


theorem one_fixed_smooth_observation_recovers_every_actual_gauged_reading_from_the_normalized_atom_matrix :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    ∀ (a b : P) (D : Set E4) (τ : E4 → V ≃ₗᵢ[ℝ] V),
    let χ := extChartAt (𝓡 4) a
    let q := fun z => χ.symm z
    let T := trivializationAt V (ASDAdjoint.Fiber E) a
    let R := restrictedFrame E b
    let U := normalizedActualAdjointFrame E b
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let read := fun z (Y : ASDAdjoint.Section E) =>
      τ z (T.continuousLinearMapAt ℝ (q z) (Y (q z)))
    let frame := fun z (B : E.Fiber (q z) ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (Y : ASDAdjoint.Section E) (v : E.Fiber (q z)),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (read z Y) (B v) =
          B (ASDAdjoint.AdjointFiber.toEnd _ (Y (q z)) v)
    IsOpen D → D ⊆ χ.target → MapsTo q D T.baseSet →
    MapsTo q D (complementFrameDomain E b) →
    ContDiffOn ℝ ∞ (fun z => (τ z).toContinuousLinearEquiv.toContinuousLinearMap) D →
    (∀ z ∈ D, ∃ B, frame z B) →
    ∃ (J₀ : E4 → Matrix2 →L[ℝ] V) (C₀ : ℝ), 0 < C₀ ∧
      ContDiffOn ℝ ∞ J₀ D ∧
      (∀ z ∈ D, ‖J₀ z‖ ≤ C₀) ∧
      (∀ z ∈ D, ∀ y : ASDAdjoint.Fiber E (q z),
        J₀ z (matrixRead (U (q z) y)) =
          τ z (T.continuousLinearMapAt ℝ (q z) y)) ∧
      (∀ z ∈ D, ∀ B, frame z B →
        let M := op.symm ((B.symm.trans (R (q z))).toContinuousLinearEquiv.toContinuousLinearMap)
        M * star M = 1 → star M * M = 1 →
        ∀ u₀ g : SU2, (g : Matrix2) = M * (u₀ : Matrix2) * star M →
        ∀ y : ASDAdjoint.Fiber E (q z),
          J₀ z ((g : Matrix2) * matrixRead (U (q z) y) * ((g⁻¹ : SU2) : Matrix2)) =
          actualAd u₀ (τ z (T.continuousLinearMapAt ℝ (q z) y))) ∧
      ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (Ω : Set E4) (d : E4 → E4) (L : E4 → V →L[ℝ] F),
        MapsTo d Ω D → ContDiffOn ℝ ∞ d Ω → ContDiffOn ℝ ∞ L Ω →
        ContDiffOn ℝ ∞ (fun z => (L z).comp (J₀ (d z))) Ω ∧
        ∀ z ∈ Ω, ‖(L z).comp (J₀ (d z))‖ ≤ ‖L z‖ * C₀ := by
  classical
  intro Knot disk ν omega S G
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro P a b D τ χ q T R U op read frame hD hχ hT hR hτ hframe
  obtain ⟨σ, hσ, hpoint⟩ :=
    the_normalized_loop_reading_is_one_smooth_change_from_the_entire_chosen_lift_with_its_exact_unitary_matrix
      S a b D τ hD hχ hT hR hτ hframe
  obtain ⟨A, hA⟩ := split_actual_matrix_reading
  obtain ⟨J₀, hJ, hnorm, hrecover⟩ :=
    inverse_observation_on_window D σ hσ A hA
  let C₀ : ℝ := max 1 ‖A‖
  have hpos : 0 < C₀ :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbound (z : E4) (_hz : z ∈ D) : ‖J₀ z‖ ≤ C₀ :=
    (hnorm z).trans (le_max_right _ _)
  refine ⟨J₀, C₀, hpos, hJ, hbound, ?_, ?_, ?_⟩
  · intro z hz y
    have hvalue :
        U (q z) y = σ z (τ z (T.continuousLinearMapAt ℝ (q z) y)) :=
      (hpoint z hz).1 y
    rw [hvalue]
    exact hrecover z _
  · intro z hz B hB M hM hS u₀ g hg y
    let x := τ z (T.continuousLinearMapAt ℝ (q z) y)
    have hy : U (q z) y = σ z x := (hpoint z hz).1 y
    have hmatrix (v : V) :
        matrixRead (σ z v) = M * matrixRead v * star M :=
      (hpoint z hz).2.2.2 B hB v
    have htransport :
        (g : Matrix2) * matrixRead (σ z x) * ((g⁻¹ : SU2) : Matrix2) =
          matrixRead (σ z (actualAd u₀ x)) :=
      transport_actual_adjoint_action (σ z) M hM hS hmatrix u₀ g hg x
    rw [hy, htransport]
    exact hrecover z (actualAd u₀ x)
  · intro F instF instR Ω d L hd hs hL
    exact project_observation_on_sheet D J₀ C₀ hJ hbound Ω d L hd hs hL

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalGaugeReadingOfEveryAdjointValueIsOneSmoothLinearObservationOfTheNormalizedAtom
