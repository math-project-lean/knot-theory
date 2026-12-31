import KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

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
open OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private pointTensorOfReadout pointTensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDHighNativeDomainHasItsPhysicalChartAndAffineConfiguration
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
set_option maxRecDepth 50000
set_option maxHeartbeats 39000000
set_option synthInstance.maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature

universe u

/-- A product entry is the sum of exactly two complex products.  We use
the elementwise norm throughout, including on the intermediate product. -/
private theorem two_by_two_product_bound (A B : Matrix2) :
    ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).2
  intro i j
  have term (k : Fin 2) :
      ‖A i k * B k j‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
      (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
  calc
    ‖(A * B) i j‖ =
        ‖A i 0 * B 0 j + A i 1 * B 1 j‖ := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    _ ≤ ‖A i 0 * B 0 j‖ + ‖A i 1 * B 1 j‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖A‖ * ‖B‖ := add_le_add (term 0) (term 1)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

/-- The two factors acting on an observed matrix are bounded in the
same norm.  The right factor is the actual star of the left one. -/
private theorem bounds_on_both_sides (g : SU2) :
    ‖(g : Matrix2)‖ ≤ 1 ∧ ‖star (g : Matrix2)‖ ≤ 1 := by
  let U : Matrix2 := g
  have hrow : U * Uᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.property).1
  have hsum (i : Fin 2) :
      Complex.normSq (U i 0) + Complex.normSq (U i 1) = 1 := by
    have h := congrArg (fun P : Matrix2 => (P i i).re) hrow
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re] at h
    simpa [Complex.normSq_apply] using h
  have hentry (i j : Fin 2) : ‖U i j‖ ≤ 1 := by
    have hs : Complex.normSq (U i j) ≤ 1 := by
      fin_cases j
      · exact (le_add_of_nonneg_right (Complex.normSq_nonneg (U i 1))).trans (hsum i).le
      · exact (le_add_of_nonneg_left (Complex.normSq_nonneg (U i 0))).trans (hsum i).le
    rw [Complex.normSq_eq_norm_sq] at hs
    nlinarith
  have hu : ‖U‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr hentry
  refine ⟨hu, ?_⟩
  change ‖Uᴴ‖ ≤ 1
  rw [Matrix.norm_conjTranspose]
  exact hu

/-- A single family of continuous maps works on every input matrix.
In particular the constant does not depend on the chosen frame change. -/
private theorem uniform_matrix_action :
    ∃ F : SU2 → Matrix2 →L[ℝ] Matrix2,
      (∀ g A, F g A = (g : Matrix2) * A * star (g : Matrix2)) ∧
      ∀ g A, ‖F g A‖ ≤ 4 * ‖A‖ := by
  let R (g : SU2) : Matrix2 →ₗ[ℝ] Matrix2 :=
    { toFun := fun A => (g : Matrix2) * A * star (g : Matrix2)
      map_add' := by
        intro A B
        change (g : Matrix2) * (A + B) * star (g : Matrix2) =
          (g : Matrix2) * A * star (g : Matrix2) +
          (g : Matrix2) * B * star (g : Matrix2)
        rw [mul_add, add_mul]
      map_smul' := by
        intro r A
        change (g : Matrix2) * (r • A) * star (g : Matrix2) =
          r • ((g : Matrix2) * A * star (g : Matrix2))
        rw [mul_smul_comm, smul_mul_assoc] }
  refine ⟨fun g => (R g).toContinuousLinearMap, fun _ _ => rfl, ?_⟩
  intro g A
  let U : Matrix2 := g
  obtain ⟨hl, hr⟩ := bounds_on_both_sides g
  have hleft : ‖U * A‖ ≤ 2 * ‖A‖ := by
    calc
      ‖U * A‖ ≤ 2 * ‖U‖ * ‖A‖ := two_by_two_product_bound U A
      _ ≤ 2 * 1 * ‖A‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl (by norm_num)) (norm_nonneg A)
      _ = 2 * ‖A‖ := by rw [mul_one]
  change ‖U * A * star U‖ ≤ 4 * ‖A‖
  calc
    ‖U * A * star U‖ ≤ 2 * ‖U * A‖ * ‖star U‖ :=
      two_by_two_product_bound (U * A) (star U)
    _ ≤ 2 * (2 * ‖A‖) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hleft (by norm_num)) hr
        (norm_nonneg _) (by positivity)
    _ = 4 * ‖A‖ := by ring

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- Identify entries by applying the given action to the preimages of
the two standard basis vectors. This keeps the original complex frame. -/
private theorem entries_from_fiber_action
    (S : ASDSetup.Raw.{u} disk ν omega) (q : NativeP S)
    (B : S.bundle.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (t : ASDAdjoint.Fiber S.bundle q) (D : ASDAdjoint.AdjointModel)
    (hD : ∀ w, ASDAdjoint.AdjointFiber.toEnd SU2Model D (B w) =
      B (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) t w)) :
    ASDAdjoint.modelMatrix (AdjointUnitaryConjugation.adjointConjugation S.bundle q B t) =
      ASDAdjoint.modelMatrix D := by
  let U := AdjointUnitaryConjugation.adjointConjugation S.bundle q B
  have hU : ASDAdjoint.AdjointFiber.toEnd SU2Model (U t) =
      ASDAdjoint.conjugateInFrame S.bundle q B t :=
    congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value S.bundle q B) t
  have hact (x : SU2Model) :
      ASDAdjoint.AdjointFiber.toEnd SU2Model (U t) x =
      ASDAdjoint.AdjointFiber.toEnd SU2Model D x := by
    rw [hU]
    change B (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) t (B.symm x)) = _
    have hx := hD (B.symm x)
    rw [B.apply_symm_apply] at hx
    exact hx.symm
  funext i j
  exact congrArg (fun x : SU2Model => x i)
    (hact (EuclideanSpace.basisFun (Fin 2) ℂ j))

/-- Decode before evaluating. The linearity is on the entire physical
read space, even away from the range of a particular curvature sequence. -/
private theorem fixed_pair_read
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (q : NativeP S) (v : Fin 2 → TangentSpace (𝓡 4) q)
      (B : S.bundle.Fiber q ≃ₗᵢ[ℂ] SU2Model),
      ∃ L : ActualReadVector →L[ℝ] Matrix2,
        ∀ Y : ASDClosedGraph.TwoForm S.bundle,
          L (readOriginalFullCurvature S Y q) =
            ASDAdjoint.modelMatrix
              (AdjointUnitaryConjugation.adjointConjugation S.bundle q B (Y q v)) := by
  intro q v B
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  let G := S.completion
  let P := ASDGeometry.Complement G
  let fb := S.adjoint.fiberBundle
  let vb := S.adjoint.vectorBundle
  let sb := S.adjoint.smoothBundle
  let ng : ∀ p : P, NormedAddCommGroup (S.bundle.Fiber p) :=
    FramedSU2Bundle.normedFiber S.bundle
  let ip : ∀ p : P, InnerProductSpace ℂ (S.bundle.Fiber p) :=
    FramedSU2Bundle.hermitianFiber S.bundle
  let rn : ∀ p : P, NormedSpace ℝ (S.bundle.Fiber p) :=
    FramedSU2Bundle.realNormedFiber S.bundle
  let st : ∀ p : P, IsScalarTower ℝ ℂ (S.bundle.Fiber p) :=
    FramedSU2Bundle.scalarTower S.bundle
  let fd : ∀ p : P, FiniteDimensional ℂ (S.bundle.Fiber p) :=
    fun p => ASDAdjoint.fiberFiniteDimensional S.bundle p
  let cp : ∀ p : P, CompleteSpace (S.bundle.Fiber p) :=
    fun p => ASDAdjoint.fiberCompleteSpace S.bundle p
  let ag : ∀ p : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle p) :=
    fun p => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber p)))
  let ai : ∀ p : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle p) :=
    fun p => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber p)))
  let an : ∀ p : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle p) :=
    fun p => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber p)))
  let ms : MeasurableSpace P := borel P
  let bs : BorelSpace P := ⟨rfl⟩
  let T := pointTensorOfReadout S.bundle S.adjoint S.metricData.metric q 2
  let V : ActualReadVector →ₗ[ℝ] ASDAdjoint.Fiber S.bundle q :=
    { toFun := fun y => T y v
      map_add' := by
        intro x y
        change T (x + y) v = T x v + T y v
        rw [map_add, _root_.add_apply]
      map_smul' := by
        intro r x
        change T (r • x) v = r • T x v
        rw [map_smul, _root_.smul_apply] }
  have recover (Y : ASDClosedGraph.TwoForm S.bundle) :
      V (readOriginalFullCurvature S Y q) = Y q v := by
    let A : ASDAdjoint.CovariantTensor S.bundle 2 :=
      fun p => (Y p).toContinuousMultilinearMap
    have hrd : T (readOriginalFullCurvature S Y q) = A q := by
      have h0 := unweighted_tensor_readout ASDDomains.coefficientBasis S.metricData.metric A q
      change T (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
        ASDDomains.coefficientBasis (fun _ => 1) A q) = A q
      rw [h0]
      exact pointTensor_readout S.bundle S.adjoint S.metricData.metric q 2 (A q)
    exact congrArg (fun F => F v) hrd
  let R := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  let entry := fun (i j : Fin 2) (A : ASDAdjoint.EndModel) =>
    A (EuclideanSpace.basisFun (Fin 2) ℂ j) i
  let M : ASDAdjoint.AdjointModel →ₗ[ℝ] Matrix2 :=
    { toFun := ASDAdjoint.modelMatrix
      map_add' := by
        intro x y
        funext i j
        exact congrArg (entry i j) (map_add R x y)
      map_smul' := by
        intro r x
        funext i j
        exact congrArg (entry i j) (map_smul R r x) }
  let U := AdjointUnitaryConjugation.adjointConjugation S.bundle q B
  let L := M.comp (U.toLinearEquiv.toLinearMap.comp V)
  refine ⟨L.toContinuousLinearMap, ?_⟩
  intro Y
  change M (U (V (readOriginalFullCurvature S Y q))) = M (U (Y q v))
  rw [recover Y]

theorem one_family_of_bounded_linear_observations_recovers_all_actual_unitary_matrix_entries_on_a_tangent_pair :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    ∀ (q : NativeP S) (v : Fin 2 → TangentSpace (𝓡 4) q)
      (B : E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
      ∃ (J : SU2 → ActualReadVector →L[ℝ] Matrix2) (C : ℝ),
        0 ≤ C ∧ (∀ g y, ‖J g y‖ ≤ C * ‖y‖) ∧
        (∀ (g : SU2) (Y : ASDClosedGraph.TwoForm E),
          J g (readOriginalFullCurvature S Y q) =
            (g : Matrix2) * ASDAdjoint.modelMatrix
              (AdjointUnitaryConjugation.adjointConjugation E q B (Y q v)) * star (g : Matrix2)) ∧
        ∀ (g : SU2) (Y : ASDClosedGraph.TwoForm E) (D : ASDAdjoint.AdjointModel),
          (∀ w, ASDAdjoint.AdjointFiber.toEnd SU2Model D (B w) =
            B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (Y q v) w)) →
          J g (readOriginalFullCurvature S Y q) =
            (g : Matrix2) * ASDAdjoint.modelMatrix D * star (g : Matrix2) := by
  intro Knot disk ν omega S E q v B
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  obtain ⟨L, hL⟩ := fixed_pair_read S q v B
  obtain ⟨F, hF, hbound⟩ := uniform_matrix_action
  let J (g : SU2) : ActualReadVector →L[ℝ] Matrix2 := (F g).comp L
  have hnorm (g : SU2) (y : ActualReadVector) :
      ‖J g y‖ ≤ 4 * ‖L‖ * ‖y‖ := by
    calc
      ‖J g y‖ = ‖F g (L y)‖ := rfl
      _ ≤ 4 * ‖L y‖ := hbound g (L y)
      _ ≤ 4 * (‖L‖ * ‖y‖) :=
        mul_le_mul_of_nonneg_left (L.le_opNorm y) (by norm_num)
      _ = 4 * ‖L‖ * ‖y‖ := (mul_assoc _ _ _).symm
  have hread (g : SU2) (Y : ASDClosedGraph.TwoForm E) :
      J g (readOriginalFullCurvature S Y q) =
        (g : Matrix2) * ASDAdjoint.modelMatrix
          (AdjointUnitaryConjugation.adjointConjugation E q B (Y q v)) * star (g : Matrix2) := by
    change F g (L (readOriginalFullCurvature S Y q)) = _
    rw [hL Y, hF]
  refine ⟨J, 4 * ‖L‖, by positivity, hnorm, hread, ?_⟩
  intro g Y D hD
  have hm := entries_from_fiber_action S q B (Y q v) D hD
  exact (hread g Y).trans
    (congrArg (fun A : Matrix2 => (g : Matrix2) * A * star (g : Matrix2)) hm)

end KnotHolonomy.ProofExecution20261113.OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature
