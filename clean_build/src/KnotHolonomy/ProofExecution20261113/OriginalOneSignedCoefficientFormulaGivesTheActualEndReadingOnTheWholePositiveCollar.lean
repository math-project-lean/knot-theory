import KnotHolonomy.ProofExecution20261113.OriginalAnyOpenEndHasTheTrueSmoothTimeAndSpatialCoframeOnOrdinaryChartTargets
import KnotHolonomy.ProofExecution20261113.OriginalActualEndFrameGradientLimitsGiveTheSameProjectedTimedLiftInEachWindow

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

open OriginalUnitaryChangesOfChartFrameSupplyTheActualMatrixTransport
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)

open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalFullPerturbedBodyHasItsActualEnergyControl
open OriginalOneFixedFrameChangeTransfersTheActualPairLimitsThroughTheFullMetricHodgeProjection
set_option maxRecDepth 56000
set_option maxHeartbeats 90000000
set_option synthInstance.maxHeartbeats 1650000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

open OriginalAnyOpenEndHasTheTrueSmoothTimeAndSpatialCoframeOnOrdinaryChartTargets
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open OriginalASDPerturbedOpenEndsHaveTheirActualInverseTangents
open private endSlice sliceParameter slice_off_axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private end_unitary_read original_wedge_matrix from
  KnotHolonomy.ProofExecution20261113.OriginalActualEndFrameGradientLimitsGiveTheSameProjectedTimedLiftInEachWindow
open private model_action from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndMatricesActOnTheirActualAdjointFibers
set_option maxHeartbeats 780000000
set_option maxRecDepth 163000
set_option synthInstance.maxHeartbeats 5500000
set_option synthInstance.maxSize 6800

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSignedCoefficientFormulaGivesTheActualEndReadingOnTheWholePositiveCollar

universe u

private theorem expand_pair {U : Type*} [AddCommGroup U] [Module ℝ U]
    (A : MultilinearMap ℝ (fun _ : Fin 2 => Model 4) U)
    (b : Fin 4 → Model 4) (c d : Fin 4 → ℝ) :
    A ![∑ a, c a • b a, ∑ a, d a • b a] =
      ∑ a, ∑ t, (c a * d t) • A ![b a,b t] := by
  let σ : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
    { toFun := fun w => (w 0,w 1)
      invFun := fun p => ![p.1,p.2]
      left_inv := by intro w; funext i; fin_cases i <;> rfl
      right_inv := by intro p; rfl }
  let f := fun p : Fin 4 × Fin 4 => (c p.1 * d p.2) • A ![b p.1,b p.2]
  have he : (![∑ a, c a • b a, ∑ a, d a • b a] : Fin 2 → Model 4) =
      fun i => ∑ a, (![c,d] i a) • b a := by
    funext i
    fin_cases i <;> rfl
  rw [he, A.map_sum]
  refine Eq.trans (b := ∑ p, f p) ?_ (Fintype.sum_prod_type f)
  apply Fintype.sum_equiv σ
  intro w
  rw [A.map_smul_univ, Fin.prod_univ_two]
  have h : (fun i => b (w i)) = ![b (w 0), b (w 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  rfl

private def readLinear : ASDAdjoint.AdjointModel →ₗ[ℝ] Matrix2 where
  toFun := ASDAdjoint.modelMatrix
  map_add' := OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix.2.2.1
  map_smul' r v := by
    ext i j
    rfl

private theorem frame_change {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G)
    (b q : ASDGeometry.Complement G)
    (C : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (T : Matrix2) (hT : T ∈ SU2)
    (hC : ∀ w, (Matrix.toEuclideanCLM : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model)) T (restrictedFrame E b q w) = C w)
    (t : ASDAdjoint.Fiber E q) :
    readLinear (normalizedActualAdjointFrame E b q t) =
      star T * readLinear (AdjointUnitaryConjugation.adjointConjugation E q C t) * T := by
  let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
  have hact (A : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (w : E.Fiber q) :
      op (readLinear (AdjointUnitaryConjugation.adjointConjugation E q A t)) (A w) =
        A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) t w) := by
    let s := AdjointUnitaryConjugation.adjointConjugation E q A t
    have hm : ASDAdjoint.AdjointFiber.toEnd SU2Model s (A w) = op (readLinear s) (A w) :=
      model_action s (readLinear s) rfl (A w)
    refine hm.symm.trans ?_
    have he : ASDAdjoint.AdjointFiber.toEnd SU2Model s =
        ASDAdjoint.conjugateInFrame E q A t :=
      congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value E q A) t
    rw [he]
    change A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) t (A.symm (A w))) = _
    rw [A.symm_apply_apply]
  let B := restrictedFrame E b q
  let Y := readLinear (normalizedActualAdjointFrame E b q t)
  let M := readLinear (AdjointUnitaryConjugation.adjointConjugation E q C t)
  have hmul : T * Y = M * T := by
    apply op.injective
    rw [map_mul, map_mul]
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := B.surjective x
    change op T (op (readLinear (AdjointUnitaryConjugation.adjointConjugation E q B t)) (B w)) =
      op M (op T (B w))
    have htw : op T (B w) = C w := hC w
    rw [hact, htw]
    exact (hC _).trans (hact C w).symm
  have hunit : star T * T = 1 := Matrix.mem_unitaryGroup_iff'.mp hT.1
  change Y = star T * M * T
  rw [mul_assoc, ← hmul, ← mul_assoc, hunit, one_mul]

private theorem wedge_sum (H : Fin 4 → ℝ) (B : Fin 4 → Fin 3 → ℝ)
    (A : Model 3 →L[ℝ] Matrix2) (e : Fin 3 → Model 3) (i j : Fin 4) :
    H i • ((2 * Real.pi^2) • A (∑ k, B j k • e k)) -
      H j • ((2 * Real.pi^2) • A (∑ k, B i k • e k)) =
    ∑ k, (2 * Real.pi^2 * (H i * B j k - H j * B i k)) • A (e k) := by
  simp only [map_sum, map_smul, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← sub_smul]
  congr 1
  ring

private theorem collect_terms (g T : Matrix2) (u v : Fin 4 → ℝ)
    (c : Fin 4 → Fin 4 → Fin 3 → ℝ) (A : Fin 3 → Matrix2) :
    g * (∑ i, ∑ j, (u i * v j) • (star T * (∑ k, c i j k • A k) * T)) * star g =
    ∑ k, (∑ i, ∑ j, u i * v j * c i j k) • ((g * star T) * A k * star (g * star T)) := by
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, Finset.sum_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_mul, star_star, mul_assoc]
  rw [Finset.sum_comm (f := fun k i => ∑ j,
    (u i * (v j * c i j k)) • (g * (star T * (A k * (T * star g)))))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem one_smooth_coefficient_table_reads_the_true_timed_lift_on_any_pair_in_the_same_corrected_end_frame :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    let Z := Complement (ASDGeometry.endKnot (K := Knot) side)
    let U := {p : P | ∃ r : Completion.PositiveTime, ∃ x : Z, p = endSlice S.completion side r x}
    IsOpen U ∧
    ∀ a ∈ U, (ν : ℝ) ≠ 0 →
      let χ := extChartAt (𝓡 4) a
      let D := χ.target ∩ χ.symm ⁻¹' U
      IsOpen D ∧ χ a ∈ D ∧
      ∃ (r : Model 4 → Completion.PositiveTime) (y : Model 4 → Z)
        (c : Fin 4 → Fin 4 → Fin 3 → Model 4 → ℝ),
        ContMDiffOn 𝓘(ℝ, Model 4) 𝓘(ℝ,ℝ) ∞ r D ∧
        ContDiffOn ℝ ∞ (fun z => (r z).val) D ∧
        ContMDiffOn 𝓘(ℝ, Model 4) (𝓡 3) ∞ y D ∧
        (∀ i j k, ContDiffOn ℝ ∞ (c i j k) D) ∧
        ∀ z ∈ D, χ.symm z = endSlice S.completion side (r z) (y z) ∧
          let q := χ.symm z
          let E := S.bundle
          let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
          ∀ (b : P) (T : Matrix2), T ∈ SU2 →
          (∀ w, op T (restrictedFrame E b q w) = ASDReference.endCoefficient E side q w) →
          ∀ («Π₀» : FamilyAt Knot) (V : ∀ e, SmoothGradientOutput ν («Π₀» e))
            (path : Bool → ℝ → Perturbation) (a₀ : ActualCore S)
            (R : EndRestrictionOutput S (coreConnection S a₀))
            (W : ASDClosedGraph.TwoForm E),
            actualTimedLift S «Π₀» V path (coreConnection S a₀) R W →
            ∀ (g : SU2) (u v : Fin 4 → ℝ),
              let F := fun w : Fin 4 → ℝ => ∑ j, w j • (chartFrame a z j : Model 4)
              let Y := ASDAdjoint.modelMatrix (normalizedActualAdjointFrame E b q (W q ![F u, F v]))
              let L := (g : Matrix2) * star T
              (g : Matrix2) * Y * star (g : Matrix2) =
              if hr : 1 < (r z).val then
                let A := (V side).gradient (path side (r z).val) (R.connection side (r z) hr)
                ∑ k : Fin 3, (∑ i : Fin 4, ∑ j : Fin 4, u i * v j * c i j k z) •
                  (L * A.val (y z) (patchedConeFrame (ASDGeometry.endKnot (K := Knot) side)
                    (ν : ℝ) 1 (y z) k) * star L)
              else 0 := by
  intro K d ν omega S side
  let G := S.completion
  let := G.ambientT2
  let := G.ambientCharts
  let := G.ambientManifold
  obtain ⟨hU, hcoords⟩ :=
    each_open_end_recovers_the_full_time_and_all_velocity_components_of_the_actual_chart_frame S side
  refine ⟨hU, ?_⟩
  intro a ha hν
  obtain ⟨hD, haD, r, y, h, B, hr, hrt, hy, hh, hB, hpoint⟩ := hcoords a ha hν
  let c (i j : Fin 4) (k : Fin 3) (z : Model 4) :=
    2 * Real.pi^2 * (h i z * B j k z - h j z * B i k z)
  refine ⟨hD, haD, r, y, c, hr, hrt, hy, ?_, ?_⟩
  · intro i j k
    exact contDiffOn_const.mul (((hh i).mul (hB j k)).sub ((hh j).mul (hB i k)))
  intro z hz
  obtain ⟨hq, hvec⟩ := hpoint z hz
  refine ⟨hq, ?_⟩
  intro q E op
  let p := sliceParameter side (r z) (y z)
  let hp := slice_off_axis G side (r z) (y z)
  let Q := ASDGeometry.endPoint G side p hp
  have heq : q = Q := hq
  rw [heq]
  intro b T hT ht fam V path a₀ R W hW g u v
  let e (j : Fin 4) : Model 4 := chartFrame a z j
  let F (w : Fin 4 → ℝ) := ∑ j, w j • e j
  let N := normalizedActualAdjointFrame S.bundle b Q
  change (g : Matrix2) * readLinear (N (W Q ![F u, F v])) * star (g : Matrix2) = _
  by_cases htime : 1 < (r z).val
  · rw [dite_eq_left htime]
    let A := (V side).gradient (path side (r z).val) (R.connection side (r z) htime)
    let f := patchedConeFrame (ASDGeometry.endKnot (K := K) side) (ν : ℝ) 1 (y z)
    let X (k : Fin 3) := A.val (y z) (f k)
    obtain ⟨C, hC⟩ := end_unitary_read S.bundle side p hp
    have htC : ∀ w, op T (restrictedFrame S.bundle b Q w) = C w :=
      fun w => (ht w).trans (hC w)
    have pair (i j : Fin 4) :
        readLinear (N (W Q ![e i, e j])) =
          star T * (∑ k, c i j k z • X k) * T := by
      obtain ⟨vi, hei, hti, hsi⟩ := hvec i
      obtain ⟨vj, hej, htj, hsj⟩ := hvec j
      have hw := original_wedge_matrix S side p htime hp C hC fam V path a₀ R W hW vi vj
      change readLinear (AdjointUnitaryConjugation.adjointConjugation S.bundle Q C
        (W Q ![ASDGeometry.endVector G side p hp vi, ASDGeometry.endVector G side p hp vj])) =
        ASDGeometry.signedEndVelocity side vi • ((2 * Real.pi^2) • A.val (y z)
          (ASDGeometry.endSpatialVector G side p hp vj)) -
        ASDGeometry.signedEndVelocity side vj • ((2 * Real.pi^2) • A.val (y z)
          (ASDGeometry.endSpatialVector G side p hp vi)) at hw
      rw [hei, hej, hti, htj, hsi, hsj] at hw
      refine (frame_change S.bundle b Q C T hT htC (W Q ![e i, e j])).trans ?_
      have hsum : readLinear (AdjointUnitaryConjugation.adjointConjugation S.bundle Q C
          (W Q ![e i, e j])) = ∑ k, c i j k z • X k :=
        hw.trans (wedge_sum (fun l => h l z) (fun l k => B l k z) (A.val (y z)) f i j)
      rw [hsum]
    have hex : W Q ![F u, F v] =
        ∑ i, ∑ j, (u i * v j) • W Q ![e i, e j] :=
      expand_pair (W Q).toContinuousMultilinearMap.toMultilinearMap e u v
    rw [hex]
    simp only [map_sum, map_smul, pair]
    exact collect_terms (g : Matrix2) T u v (fun i j k => c i j k z) X
  · rw [dite_eq_right htime]
    have hInactive : ¬ ActiveEnd S Q := by
      rintro ⟨side', p', ht', hp', he⟩
      have hpp := (the_original_perturbed_open_ends_have_their_actual_inverse_tangents S).2
        side side' p p' (congrArg Subtype.val he)
      apply htime
      exact (show 1 < p.2.val by rw [hpp.2]; exact ht')
    rw [hW.1 Q hInactive]
    change (g : Matrix2) * readLinear (N 0) * star (g : Matrix2) = 0
    rw [map_zero, map_zero, mul_zero, zero_mul]

end KnotHolonomy.ProofExecution20261113.OriginalOneSignedCoefficientFormulaGivesTheActualEndReadingOnTheWholePositiveCollar
