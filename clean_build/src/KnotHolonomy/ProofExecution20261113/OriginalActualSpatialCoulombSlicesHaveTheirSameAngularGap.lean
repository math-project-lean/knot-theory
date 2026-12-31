import KnotHolonomy.ProofExecution20261113.OriginalAngularMatrixDifferenceControlsBothActualScalarGaps
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientEndAdjointGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDEndSpatialJetHasActualProductL2Bounds
import KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
import KnotHolonomy.ProofExecution20261113.AdjointHigherCovariantJets
import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeConnectionVariation
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeCollarAdmission
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HolderBracket
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeSmoothCore
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeHilbert
import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothHessian
import KnotHolonomy.Dots.Development.SphereIntegration.ComplementTubeBall
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeMeasureSupport

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development SphereIntegration SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace GaugeGeometry ManifoldConnections ReferenceConnection KnotHolonomy.Analysis.SU2AngularConnection FixedConeBridge KnotHolonomy.Family.KnotTubeMap
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open ASDSectors CovariantSobolev PhysicalTangentMetric PhysicalTangentMetric.PhysicalTangent
open KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped Pointwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 560000

local instance (priority := high) actualSliceOpenBorel
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    MeasurableSpace ↥G.complementOpen := borel (ASDGeometry.Complement G)

namespace KnotHolonomy.ProofExecution20261113.OriginalActualSpatialCoulombSlicesHaveTheirSameAngularGap

universe u

open KnotHolonomy.Dots.Development.BoundaryTransport
open private sliceParameter endSlice slice_spatial_derivative slice_off_axis
  endUnitary endUnitary_apply endMatrix endMatrix_mem endMatrix_entry endMatrix_action
  matrixAction oneFormMap oneFormMap_apply sliceIncrement slice_increment_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private boundaryInclusion_invertible from KnotHolonomy.ProofExecution20261113.OriginalASDEndSpatialJetHasActualProductL2Bounds
open private originalNativeAdjoint_difference_on_smoothSection from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

private theorem removeMeasuredMean
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (z₀ : Circle) (hν : 0 < (ν : ℝ)) (C : ℝ)
    (hAll : ∀ e : Bool,
    let L := ASDGeometry.endKnot (K := K) e
    let B := S.boundary e
    ∀ (η j : ConeSmoothSection L HilbertSU2)
      (A : TangentMatrixForm (𝓡 3) (M := Complement L)) (hA : ∀ p v, A p v ∈ su2),
      let outA : ConeSmoothSection L HilbertSU2 → NativeField L :=
        fun u p => (0, -hilbertNativeAdjointConnection (𝓡 3) A hA u p)
      ∀ (hAη : NativeMemL2 L ν z₀ (outA η)),
        (∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ complementTubeBall L (innerRadius L), ‖η p‖ ≤ M) →
        (∀ p, ‖j p‖ = 1) →
        (∫ p, ⟪η p,j p⟫_ℝ ∂patchedConeMeasure L ν) = 0 →
        (∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA j p = 0) →
        ∀ b : ℝ, 0 ≤ b → C * (2 * b) ≤ 1 / 2 →
        (∀ᵐ p ∂patchedConeMeasure L ν, (∑ i : Fin 3,
          ‖nativeMatrixOneForm L A hA p (patchedConeFrame L ν z₀ p i) -
            nativeMatrixOneForm L B.val B.property.1 p (patchedConeFrame L ν z₀ p i)‖ ^ 2) ≤ b ^ 2) →
        let I₀ := ∫ p, ‖η p‖ ^ 2 ∂patchedConeMeasure L ν
        let I₁ := ∫ p, extendedInner L ν z₀ p (outA η p) (outA η p) ∂patchedConeMeasure L ν
        I₀ ≤ 4 * C ^ 2 * I₁ ∧
        (0 < S.delta e → 8 * S.delta e * C < 1 →
          16 * S.delta e ^ 2 * I₀ ≤ (8 * S.delta e * C) ^ 2 * I₁ ∧
          (8 * S.delta e * C) ^ 2 < 1)) :
    ∀ e : Bool,
    let L := ASDGeometry.endKnot (K := K) e
    let B := S.boundary e
    ∀ (ζ j : ConeSmoothSection L HilbertSU2)
      (A : TangentMatrixForm (𝓡 3) (M := Complement L)) (hA : ∀ p v, A p v ∈ su2),
      let outA : ConeSmoothSection L HilbertSU2 → NativeField L :=
        fun u p => (0, -hilbertNativeAdjointConnection (𝓡 3) A hA u p)
      ∀ (hAζ : NativeMemL2 L ν z₀ (outA ζ)),
        (∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ complementTubeBall L (innerRadius L), ‖ζ p‖ ≤ M) →
        (∀ p, ‖j p‖ = 1) →
        (∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA j p = 0) →
        ∀ b : ℝ, 0 ≤ b → C * (2 * b) ≤ 1 / 2 →
        (∀ᵐ p ∂patchedConeMeasure L ν, (∑ i : Fin 3,
          ‖nativeMatrixOneForm L A hA p (patchedConeFrame L ν z₀ p i) -
            nativeMatrixOneForm L B.val B.property.1 p (patchedConeFrame L ν z₀ p i)‖ ^ 2) ≤ b ^ 2) →
        let m := (∫ p, ⟪ζ p,j p⟫_ℝ ∂patchedConeMeasure L ν) /
          (patchedConeMeasure L ν).real Set.univ
        let η : ConeSmoothSection L HilbertSU2 := ζ - m • j
        let I₀ := ∫ p, ‖η p‖ ^ 2 ∂patchedConeMeasure L ν
        let I₁ := ∫ p, extendedInner L ν z₀ p (outA ζ p) (outA ζ p) ∂patchedConeMeasure L ν
        Integrable (fun p => ‖η p‖ ^ 2) (patchedConeMeasure L ν) ∧ I₀ ≤ 4 * C ^ 2 * I₁ := by
  classical
  intro e L B ζ j A hA outA hAζ hM hj hparallel b hb hsmall hsize m η I₀ I₁
  letI := patchedConeMeasure_isFinite L hν
  have hv := patchedConeMeasure_real_univ_pos L hν (Classical.choice (complement_nonempty L))
  have hcζ : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ (fun p => ζ p) :=
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp ζ.contMDiff
  have hcj : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ (fun p => j p) :=
    (contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp j.contMDiff
  obtain ⟨M,hM,hζ⟩ := hM
  obtain ⟨D,hD⟩ :=
    (complementTubeBall_compl_isCompact L (innerRadius_pos L)
      ((innerRadius_lt_outerRadius L).trans (outerRadius_lt_tubeRadius L)).le).exists_bound_of_continuousOn
        hcζ.continuous.continuousOn
  have hi : Integrable (fun p => ⟪ζ p,j p⟫_ℝ) (patchedConeMeasure L ν) := by
    refine (integrable_const (max M D)).mono'
      (hcζ.continuous.inner hcj.continuous).aestronglyMeasurable ?_
    filter_upwards with p
    refine (norm_inner_le_norm (𝕜 := ℝ) (ζ p) (j p)).trans ?_
    rw [hj, mul_one]
    by_cases hp : p ∈ complementTubeBall L (innerRadius L)
    · exact (hζ p hp).trans (le_max_left _ _)
    · exact (hD p hp).trans (le_max_right _ _)
  have hproj (p : Complement L) : ⟪η p,j p⟫_ℝ = ⟪ζ p,j p⟫_ℝ - m := by
    change ⟪ζ p - m • j p,j p⟫_ℝ = _
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hj, one_pow, mul_one]
  have hm : (∫ p, ⟪η p,j p⟫_ℝ ∂patchedConeMeasure L ν) = 0 := by
    simp_rw [hproj]
    rw [integral_sub hi (integrable_const m), integral_const, smul_eq_mul, mul_comm]
    unfold m
    rw [div_mul_cancel₀ _ hv.ne', sub_self]
  have hη : ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ complementTubeBall L (innerRadius L), ‖η p‖ ≤ R := by
    refine ⟨M + |m|, add_nonneg hM (abs_nonneg _), ?_⟩
    intro p hp
    change ‖ζ p - m • j p‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add (hζ p hp) ?_)
    rw [norm_smul, Real.norm_eq_abs, hj, mul_one]
  have hder : outA η = outA ζ := by
    funext p
    have hh : hilbertNativeAdjointConnection (𝓡 3) A hA η p =
        hilbertNativeAdjointConnection (𝓡 3) A hA ζ p := by
      apply ContinuousLinearMap.ext
      intro v
      have hz := hcζ.mdifferentiable (by simp) p
      have hx := hcj.mdifferentiable (by simp) p
      have hr : MDifferentiableAt (𝓡 3) 𝓘(ℝ,ℝ) (fun _ : Complement L => m) p :=
        mdifferentiableAt_const
      have hmx : MDifferentiableAt (𝓡 3) 𝓘(ℝ,HilbertSU2)
          (fun q : Complement L => m • j q) p := hr.smul hx
      calc
        _ = hilbertNativeAdjointConnection (𝓡 3) A hA ζ p v -
            m • hilbertNativeAdjointConnection (𝓡 3) A hA j p v := by
          change hilbertNativeAdjointConnection (𝓡 3) A hA
            (fun q => ζ q - m • j q) p v = _
          rw [nativeHilbertConnection_apply_bracket, nativeHilbertConnection_apply_bracket,
            nativeHilbertConnection_apply_bracket, mvfderiv_fun_sub hz hmx, mvfderiv_fun_smul hr hx]
          simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
            mvfderiv_const, zero_apply, zero_smul, add_zero, map_sub, map_smul, smul_add]
          abel
        _ = _ := by rw [hparallel, zero_apply, smul_zero, sub_zero]
    dsimp only [outA]
    rw [hh]
  have ii : Integrable (fun p => ‖η p‖ ^ 2) (patchedConeMeasure L ν) := by
    have cη := ((contMDiff_trivial_section_iff (𝓡 3) HilbertSU2 _).mp η.contMDiff).continuous
    refine (integrable_const ((max M D + |m|) ^ 2)).mono'
      (cη.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    change ‖ζ p - m • j p‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · by_cases hp : p ∈ complementTubeBall L (innerRadius L)
      · exact (hζ p hp).trans (le_max_left _ _)
      · exact (hD p hp).trans (le_max_right _ _)
    · rw [norm_smul, Real.norm_eq_abs, hj, mul_one]
  refine ⟨ii,?_⟩
  have hAη : NativeMemL2 L ν z₀ (outA η) := by rw [hder]; exact hAζ
  have h := hAll e η j A hA hAη hη hj hm hparallel b hb hsmall hsize
  unfold I₁
  rw [← hder]
  exact h.1

private theorem coefficientMatrix
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) e p ∉ Set.range (Completion.surfaceMap disk)),
    let q := ASDGeometry.endPoint G e p hp;
    ∀ T : ASDAdjoint.Fiber E q,
      toMatrix (AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficient E e q T)) = endMatrix E e p hp T := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro e p hp q T
  obtain ⟨W,hW⟩ := original_actual_end_adjoint_framing_from_existing_unitary_conjugation E e p hp
  have hc : originalActualAdjointEndCoefficient E e q T = W T := by
    unfold originalActualAdjointEndCoefficient
    rw [← hW T]
    exact original_model_adjoint_coefficient_retraction_full_value (W T)
  have hbase : q.val ∈ (if e then E.outer else E.inner).baseSet := by
    let ep : UnitS3 × Completion.EndTime := (p.1,Completion.positiveTimeToEndTime p.2)
    cases e
    · exact E.inner_end ⟨ep,rfl⟩
    · exact E.outer_end ⟨ep,rfl⟩
  let U := endUnitary E e p hp
  have hInv (v : SU2Model) : U.symm v =
      (if e then E.outer.symmL ℂ q.val v else E.inner.symmL ℂ q.val v) := by
    have hU : ASDReference.endCoefficient E e q (U.symm v) = v :=
      (endUnitary_apply E e p hp _).trans (U.apply_symm_apply v)
    have hrec := original_actual_end_framing_inverse_value E e q hbase (U.symm v)
    rw [hU] at hrec
    exact hrec.symm
  rw [hc, AdjointModelIdentification.modelIdentification_full_value]
  ext i l
  let v := EuclideanSpace.basisFun (Fin 2) ℂ l
  change ASDAdjoint.AdjointFiber.toEnd SU2Model (W T) v i = _
  rw [hW, original_actual_endomorphism_coefficient_full_value E e q hbase T v,
    ← hInv, endMatrix_entry]

private theorem actualMatrixCommutator
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (hp : ASDGeometry.openEndMap (d := disk) e p ∉ Set.range (Completion.surfaceMap disk)),
    let q := ASDGeometry.endPoint G e p hp;
    ∀ U V B T : ASDAdjoint.Fiber E q,
      (∀ z : E.Fiber q, ASDAdjoint.AdjointFiber.toEnd _ U z - ASDAdjoint.AdjointFiber.toEnd _ V z =
        ASDAdjoint.AdjointFiber.toEnd _ B (ASDAdjoint.AdjointFiber.toEnd _ T z) -
        ASDAdjoint.AdjointFiber.toEnd _ T (ASDAdjoint.AdjointFiber.toEnd _ B z)) →
      let read := fun (x : ASDAdjoint.Fiber E q) => AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficient E e q x);
      read U - read V = SU2HolderBracket.bracket (read B) (read T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro e p hp q U V B T hd read
  apply toActual.injective
  apply Subtype.val_injective
  change toMatrix (read U - read V) = toMatrix (SU2HolderBracket.bracket (read B) (read T))
  rw [map_sub, SU2HolderBracket.bracket_matrix]
  dsimp only [read]
  rw [coefficientMatrix E e p hp U,coefficientMatrix E e p hp V,
    coefficientMatrix E e p hp B,coefficientMatrix E e p hp T]
  ext i l
  let ξ := (endUnitary E e p hp).symm (EuclideanSpace.basisFun (Fin 2) ℂ l)
  have hact (a c : ASDAdjoint.Fiber E q) :
      (endMatrix E e p hp a * endMatrix E e p hp c) i l =
        ASDReference.endCoefficient E e q (ASDAdjoint.AdjointFiber.toEnd _ a
          (ASDAdjoint.AdjointFiber.toEnd _ c ξ)) i := by
    rw [Matrix.mul_apply]
    have he := congrArg (fun z : SU2Model => z i)
      (endMatrix_action E e p hp a (ASDAdjoint.AdjointFiber.toEnd _ c ξ))
    change (∑ k : Fin 2, endMatrix E e p hp a i k *
      ASDReference.endCoefficient E e q (ASDAdjoint.AdjointFiber.toEnd _ c ξ) k) = _ at he
    refine Eq.trans ?_ he
    refine Finset.sum_congr rfl ?_
    intro k _
    exact congrArg (fun r : ℂ => endMatrix E e p hp a i k * r)
      (endMatrix_entry E e p hp c k l)
  rw [Matrix.sub_apply, Matrix.sub_apply, hact, hact, endMatrix_entry, endMatrix_entry]
  have he := congrArg (fun z : E.Fiber q => endUnitary E e p hp z) (hd ξ)
  rw [map_sub, map_sub] at he
  simp only [← endUnitary_apply E e p hp] at he
  exact congrArg (fun z : SU2Model => z i) he

theorem the_actual_spatial_coulomb_slices_have_the_same_angular_gap :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (ell : ℕ) (z₀ : Circle),
  0 < (ν : ℝ) → (ν : ℝ) * omega = (ell : ℝ) → 0 < omega → omega < 1 / 2 →
  S.BoundaryIsFlat →
  (∀ e : Bool,
    ∃ (β : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ) (R : ℝ),
      ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧ 0 < R ∧
      NativeCollarNormalForm (ASDGeometry.endKnot (K := K) e) (S.boundary e).val omega β R) →
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  let Adj := ASDAdjoint.Fiber E;
  let Tan := TangentSpace (𝓡 4) (M := P);
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let T := ASDAdjoint.CovariantTensor E 0;
  let coef := fun (v : T) (q : P) =>
    (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g q b (v q) : Z);
  let φ := S.weight;
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S (fun _ => True) →
  let off := fun (e : Bool) (z : UnitS3 × Completion.PositiveTime) =>
    ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let read := fun (e : Bool) (q : P) (x : Adj q) =>
    (idColor (originalActualAdjointEndCoefficient E e q x) : HilbertSU2);
  let Core₁ := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 1;
  ∃ C : ℝ, 0 < C ∧
  ∀ (β : ASDAdjoint.CovariantTensor E 1),
  let A := ASDAdjoint.addToConnection E Aref β;
  ∀ (DA : ASDAdjoint.NativeAdjointConnection E J A) (j : T),
    CovariantSobolev.SmoothTensor ad j →
    (∀ q : P, ‖j q 0‖ = 1) →
    (∀ (q : P) (v : Tan q) (s : E.Fiber q),
      ASDAdjoint.AdjointFiber.toEnd _ (Dref.val (fun p => j p 0) q v) s =
        ASDAdjoint.AdjointFiber.toEnd _ (j q 0) (ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) s) -
        ASDAdjoint.AdjointFiber.toEnd _ (β q ![v]) (ASDAdjoint.AdjointFiber.toEnd _ (j q 0) s)) →
  let grad := fun (V : T) (p : P) =>
    originalScalarGradientCoefficientIsometry ASDDomains.coefficientDimension
      (CovariantSobolev.weightedJet ad g DA.val b (fun _ => 1) V 1 p);
    let βr := fun (p : P) => CFCMetricReadout.originalTensorReadout (V := Adj) ad g p b (β p);
    ∀ (e : Bool) (tm : Completion.PositiveTime), 1 < tm.val →
    let L := ASDGeometry.endKnot (K := K) e;
    let B := S.boundary e;
    let X := Complement L;
    let mvol := patchedConeMeasure L ν;
    let z := fun y : X => (y.val,tm);
    let vel := fun (y : X) (u : TangentSpace (𝓡 3) y) =>
      (show TangentSpace Completion.ambientEndModel (z y) from
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : X → UnitS3) y u,0));
    ∃ (hp : ∀ y : X, off e (z y)) (Z₃ : FloerPerturbations.SmoothConnection L)
      (J₃ : ConeSmoothSection L HilbertSU2),
      let q := fun (y : X) => ASDGeometry.endPoint G e (z y) (hp y);
      let lift := fun (y : X) (u : TangentSpace (𝓡 3) y) =>
        ASDGeometry.endVector G e (z y) (hp y) (vel y u);
      let D₃ := hilbertNativeAdjointConnection (𝓡 3) Z₃.val Z₃.property.1;
      let F := fun (y : X) (u : TangentSpace (𝓡 3) y) =>
        nativeMatrixOneForm L Z₃.val Z₃.property.1 y u -
          nativeMatrixOneForm L B.val B.property.1 y u;
      (∀ y : X, φ (q y) = Real.exp (-S.delta e * tm.val)) ∧
      (∀ (y : X) (u : TangentSpace (𝓡 3) y), F y u = read e (q y) (β (q y) ![lift y u])) ∧
      (∀ y : X, (∑ i : Fin 3, ‖F y (patchedConeFrame L ν z₀ y i)‖ ^ 2) ≤ ‖βr (q y)‖ ^ 2) ∧
      (∀ y : X, J₃ y = read e (q y) (j (q y) 0)) ∧
      (∀ y : X, ‖J₃ y‖ = 1) ∧ (∀ y : X, D₃ J₃ y = 0) ∧
      ∀ (a : Core₁) (R : ℝ), (∀ p : P, p.val ∉ originalCompletionCompactBody disk R → a.val.val p = 0) →
      let V : T := fun p => (φ p)⁻¹ • a.val.val p;
      ∃ ζ : ConeSmoothSection L HilbertSU2,
        (∀ y : X, ζ y = read e (q y) (V (q y) 0)) ∧
        (∃ M : ℝ, 0 ≤ M ∧ ∀ y : X, ‖ζ y‖ ≤ M) ∧
        (∀ (y : X) (u : TangentSpace (𝓡 3) y),
          D₃ ζ y u = read e (q y) (DA.val (fun p => V p 0) (q y) (lift y u))) ∧
        (∀ y : X, (∑ i : Fin 3, ‖D₃ ζ y (patchedConeFrame L ν z₀ y i)‖ ^ 2) ≤ ‖grad V (q y)‖ ^ 2) ∧
        (∀ y : X, ⟪ζ y,J₃ y⟫_ℝ = ⟪coef V (q y),coef j (q y)⟫_ℝ) ∧
        (∀ (y : X) (d : ℝ), ‖ζ y - d • J₃ y‖ = ‖coef V (q y) - d • coef j (q y)‖) ∧
        ∀ b₀ : ℝ, 0 ≤ b₀ → C * (2 * b₀) ≤ 1 / 2 →
          (∀ᵐ y ∂mvol, ‖βr (q y)‖ ^ 2 ≤ b₀ ^ 2) →
          MemLp (fun y => grad V (q y)) 2 mvol →
          let m := (∫ y, ⟪coef V (q y),coef j (q y)⟫_ℝ ∂mvol) / mvol.real Set.univ;
          let I₀ := ∫ y, ‖coef V (q y) - m • coef j (q y)‖ ^ 2 ∂mvol;
          let I₁ := ∫ y, ∑ i : Fin 3, ‖D₃ ζ y (patchedConeFrame L ν z₀ y i)‖ ^ 2 ∂mvol;
          let I₄ := ∫ y, ‖grad V (q y)‖ ^ 2 ∂mvol;
          Integrable (fun y => ‖coef V (q y) - m • coef j (q y)‖ ^ 2) mvol ∧
          Integrable (fun y => ∑ i : Fin 3, ‖D₃ ζ y (patchedConeFrame L ν z₀ y i)‖ ^ 2) mvol ∧
          I₀ ≤ 4 * C ^ 2 * I₁ ∧ I₁ ≤ I₄ ∧ I₀ ≤ 4 * C ^ 2 * I₄
:= by
  classical
  intro K disk ν omega S ell z₀ hν he ho hu hflat hcollar G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref b ad hS Adj Tan μ Z T coef φ hWeight off idColor read Core₁
  letI : BorelSpace P := ⟨rfl⟩
  obtain ⟨C,hC,hAll⟩ :=
    OriginalAngularMatrixDifferenceControlsBothActualScalarGaps.the_actual_angular_connection_error_controls_both_scalar_gaps
      S ell z₀ hν he ho hu hflat hcollar
  refine ⟨C,hC,?_⟩
  intro β A DA j hj hj0 hCom grad βr e tm ht L B X mvol z vel
  have hβsmooth : SmoothTensor ad β :=
    original_actual_adjoint_connection_difference_oneform_is_native_smooth E J
      AdjointModelIdentification.modelIdentification Aref Dref β DA
  have hpar (q : P) : DA.val (fun p => j p 0) q = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.zero_apply]
    apply Subtype.ext
    let U := ASDAdjoint.AdjointFiber.toEnd _ (j q 0)
    let B := ASDAdjoint.AdjointFiber.toEnd _ (β q (fun _ => v))
    let ξ : ASDAdjoint.Section E := fun p => j p 0
    have hd : ASDAdjoint.AdjointFiber.toEnd _ (DA.val ξ q v) -
        ASDAdjoint.AdjointFiber.toEnd _ (Dref.val ξ q v) = B.comp U - U.comp B :=
      originalNativeAdjoint_difference_on_smoothSection S β DA ξ
        (original_smooth_scalar_tensor_has_smooth_native_section E J j hj) q v
    have hr : ASDAdjoint.AdjointFiber.toEnd _ (Dref.val ξ q v) = U.comp B - B.comp U := by
      apply ContinuousLinearMap.ext
      intro s
      have hv : (![v] : Fin 1 → Tan q) = fun _ => v := by
        funext i
        fin_cases i
        rfl
      have hh := hCom q v s
      rw [hv] at hh
      exact hh
    change ASDAdjoint.AdjointFiber.toEnd _ (DA.val ξ q v) = (0 : E.Fiber q →L[ℂ] E.Fiber q)
    rw [sub_eq_iff_eq_add.mp hd, hr]
    abel
  let hp : ∀ y : X, off e (z y) := fun y => slice_off_axis G e tm y
  let q := fun (y : X) => ASDGeometry.endPoint G e (z y) (hp y)
  let lift := fun (y : X) (u : TangentSpace (𝓡 3) y) =>
    ASDGeometry.endVector G e (z y) (hp y) (vel y u)
  let Z₃ : FloerPerturbations.SmoothConnection L :=
    ⟨B.val + sliceIncrement E β e tm,
     ⟨fun y u => su2.add_mem (B.property.1 y u)
       (endMatrix_mem E e (sliceParameter e tm y) (hp y) _),
       B.property.2.add (slice_increment_smooth E J β hβsmooth e tm)⟩⟩
  let D₃ := hilbertNativeAdjointConnection (𝓡 3) Z₃.val Z₃.property.1
  let F := fun (y : X) (u : TangentSpace (𝓡 3) y) =>
    nativeMatrixOneForm L Z₃.val Z₃.property.1 y u - nativeMatrixOneForm L B.val B.property.1 y u
  have hSpatial (y : X) (u : TangentSpace (𝓡 3) y) :
      ASDGeometry.endSpatialVector G e (z y) (hp y) (vel y u) = u :=
    (boundaryInclusion_invertible L y).inverse_apply_eq.mpr rfl
  have hF (y : X) (u : TangentSpace (𝓡 3) y) : F y u = read e (q y) (β (q y) ![lift y u]) := by
    apply toActual.injective
    apply Subtype.val_injective
    change toMatrix (F y u) = toMatrix (read e (q y) (β (q y) ![lift y u]))
    dsimp only [F, read, idColor]
    rw [coefficientMatrix E e (z y) (hp y), map_sub, nativeMatrixOneForm_toMatrix,
      nativeMatrixOneForm_toMatrix]
    change B.val y u + sliceIncrement E β e tm y u - B.val y u = _
    rw [add_comm,add_sub_cancel_right]
    have hw := slice_spatial_derivative G e tm (z y) rfl (hp y) (vel y u) rfl
    dsimp only at hw
    rw [hSpatial] at hw
    change endMatrix E e (z y) (hp y)
      (oneFormMap E β (q y) (mfderiv (𝓡 3) (𝓡 4) (endSlice G e tm) y u)) = _
    exact congrArg (endMatrix E e (z y) (hp y)) ((congrArg (oneFormMap E β (q y)) hw).trans
      (oneFormMap_apply E β (q y) (lift y u)))
  have hNormRead (y : X) (x : Adj (q y)) : ‖read e (q y) x‖ = ‖x‖ := by
    obtain ⟨Q,hQ⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E e (z y) (hp y)
    change ‖idColor (originalActualAdjointEndCoefficient E e (q y) x)‖ = _
    rw [idColor.norm_map,hQ,Q.norm_map]
  have hPull (V : T) (hs : SmoothTensor ad V) :
      ∃ σ : ConeSmoothSection L HilbertSU2,
        (∀ y : X, σ y = read e (q y) (V (q y) 0)) ∧
        ∀ (y : X) (u : TangentSpace (𝓡 3) y),
          D₃ σ y u = read e (q y) (DA.val (fun p => V p 0) (q y) (lift y u)) := by
    obtain ⟨_,σ,hσ,hRef⟩ :=
      OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection.same_original_native_reference_spatial_scalar_jet_is_the_boundary_covariant_derivative
        S hS e tm ht V hs
    refine ⟨σ,hσ,?_⟩
    intro y u
    let ξ : ASDAdjoint.Section E := fun p => V p 0
    let v := lift y u
    have hR := hRef y (vel y u) rfl
    change read e (q y) (jetAt ad g Dref.val V 1 (q y) ![v]) =
      hilbertNativeAdjointConnection (𝓡 3) B.val B.property.1 σ y
        (ASDGeometry.endSpatialVector G e (z y) (hp y) (vel y u)) at hR
    rw [hSpatial,actual_scalar_first_jet_is_native_derivative E J g Aref Dref] at hR
    have hvar : D₃ σ y u - read e (q y) (Dref.val ξ (q y) v) =
        SU2HolderBracket.bracket (F y u) (σ y) := by
      rw [show read e (q y) (Dref.val ξ (q y) v) = _ from hR]
      exact nativeHilbertConnection_difference L B.val Z₃.val B.property.1 Z₃.property.1 σ y u
    have hleft : σ y = read e (q y) (V (q y) 0) := hσ y
    rw [hF,hleft] at hvar
    have hcomm : read e (q y) (DA.val ξ (q y) v) - read e (q y) (Dref.val ξ (q y) v) =
        SU2HolderBracket.bracket (read e (q y) (β (q y) ![lift y u])) (read e (q y) (V (q y) 0)) := by
      apply actualMatrixCommutator E e (z y) (hp y)
      intro s
      have hd := originalNativeAdjoint_difference_on_smoothSection S β DA ξ
        (original_smooth_scalar_tensor_has_smooth_native_section E J V hs) (q y) v
      have heq : (![lift y u] : Fin 1 → Tan (q y)) = fun _ => v := by
        funext i
        fin_cases i
        rfl
      rw [heq]
      exact DFunLike.congr_fun hd s
    exact (sub_eq_iff_eq_add.mp hvar).trans (sub_eq_iff_eq_add.mp hcomm).symm
  obtain ⟨J₃,hJ₃,hDJ⟩ := hPull j hj
  have hUnit (y : X) : ‖J₃ y‖ = 1 := by rw [hJ₃,hNormRead,hj0]
  have hParallel (y : X) : D₃ J₃ y = 0 := by
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.zero_apply]
    apply norm_eq_zero.mp
    rw [hDJ,hNormRead,hpar,ContinuousLinearMap.zero_apply,norm_zero]
  have hReg :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hS (fun _ => True) hWeight
  have hW : S.EndWeightConditions (fun _ => True) := hReg.1
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hNe (p : P) : φ p ≠ 0 := ((hW.1.2.1 p).1).ne'
  have hφInv : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p : P => (φ p)⁻¹) := hφ.inv₀ hNe
  have hTime (y : X) : φ (q y) = Real.exp (-S.delta e * tm.val) := by
    have hv := hW.1.2.2.2 e (z y) ht (hp y)
    rw [if_pos trivial] at hv
    exact hv

  let frame := patchedConeFrame L ν z₀
  have hFrame (y : X) (U : (Tan (q y)) [×1]→L[ℝ] Adj (q y)) :
      (∑ i : Fin 3, ‖U ![lift y (frame y i)]‖ ^ 2) ≤
        ‖CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g (q y) b U‖ ^ 2 := by
    let p := z y
    let Q := q y
    let τ := ASDGeometry.endVector G e p (hp y) (0,1)
    have hSpatialRead := hSpatial y
    have hTimeSpatialZero : ASDGeometry.endSpatialVector G e p (hp y) (0,1) = 0 := by
      unfold ASDGeometry.endSpatialVector
      exact map_zero _
    have hBoundary : ASDGeometry.endBoundaryPoint G e p (hp y) = y := Subtype.ext rfl
    have hZero (u : TangentSpace (𝓡 3) y) : patchedConeInner L (ν : ℝ) y u 0 = 0 := by
      have h := patchedConeInner_smul_right L (ν : ℝ) (0 : ℝ) y u (0 : TangentSpace (𝓡 3) y)
      simpa only [zero_smul,zero_mul] using h
    have hgTime : g.tensor Q τ τ = 1 := by
      have h := hS.metric.2.2 e p ht (hp y) (0,1) (0,1)
      rw [hTimeSpatialZero,hBoundary] at h
      change g.tensor Q τ τ = 1*1 + patchedConeInner L (ν : ℝ) y 0 0 at h
      simpa only [mul_one,hZero,add_zero] using h
    have hgMixed (u : TangentSpace (𝓡 3) y) : g.tensor Q (lift y u) τ = 0 := by
      have h := hS.metric.2.2 e p ht (hp y) (vel y u) (0,1)
      rw [hTimeSpatialZero,hSpatialRead,hBoundary] at h
      change g.tensor Q (lift y u) τ = 0*1 + patchedConeInner L (ν : ℝ) y u 0 at h
      simpa only [zero_mul,hZero,zero_add] using h
    have hgSpace (u w : TangentSpace (𝓡 3) y) :
        g.tensor Q (lift y u) (lift y w) = patchedConeInner L (ν : ℝ) y u w := by
      have h := hS.metric.2.2 e p ht (hp y) (vel y u) (vel y w)
      rw [hSpatialRead,hSpatialRead,hBoundary] at h
      change g.tensor Q (lift y u) (lift y w) = 0*0 + patchedConeInner L (ν : ℝ) y u w at h
      simpa only [zero_mul,zero_add] using h
    let V : Fin 4 → TangentSpace (𝓡 4) Q := Fin.cons τ (fun i => lift y (frame y i))
    have hV : ∀ i j : Fin 4, g.tensor Q (V i) (V j) = if i = j then 1 else 0 := by
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simpa [V] using hgTime
        · change g.tensor Q τ (lift y (frame y j')) = _
          rw [g.symmetric,hgMixed,ite_eq_right (Ne.symm (Fin.succ_ne_zero j'))]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · change g.tensor Q (lift y (frame y i')) τ = _
          rw [hgMixed]
          simp
        · change g.tensor Q (lift y (frame y i')) (lift y (frame y j')) = _
          rw [hgSpace,patchedConeFrame_inner L hν.ne']
          simp only [Fin.succ_inj]
    let Vp (i : Fin 4) : PhysicalTangent g Q := ⟨V i⟩
    have hOrtho : Orthonormal ℝ Vp := (orthonormal_iff_ite).2 fun i j => hV i j
    have hDim : Fintype.card (Fin 4) = Module.finrank ℝ (PhysicalTangent g Q) :=
      (Module.finrank_eq_card_basis (CFCMetricReadout.originalMetricONB g Q).toBasis).symm
    have hSpan := hOrtho.linearIndependent.span_eq_top_of_card_eq_finrank hDim
    let basis := OrthonormalBasis.mk hOrtho hSpan.ge
    have hBasis : ⇑basis = Vp := OrthonormalBasis.coe_mk hOrtho hSpan.ge
    have hJNorm : ‖CFCMetricReadout.originalTensorReadout (V := Adj) (p := 1) ad g Q b U‖ ^ 2 = ∑ i : Fin 4, ‖U ![V i]‖ ^ 2 := by
      rw [CFCMetricReadout.originalTensorReadout_norm_sq ad g Q b basis U]
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ ?_
      intro a
      rw [physicalTensor_apply]
      have hArg : (fun j : Fin 1 => (basis (a j)).val) =
          ![V (Equiv.funUnique (Fin 1) (Fin 4) a)] := by
        funext j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rw [hBasis]
        rfl
      rw [hArg]
    rw [hJNorm, Fin.sum_univ_succ (fun i : Fin 4 => ‖U ![V i]‖ ^ 2)]
    simp only [V,Fin.cons_zero,Fin.cons_succ]
    exact le_add_of_nonneg_left (sq_nonneg _)

  have hField (y : X) :
      (∑ i : Fin 3, ‖F y (frame y i)‖ ^ 2) ≤ ‖βr (q y)‖ ^ 2 := by
    simp_rw [hF,hNormRead]
    exact hFrame y (β (q y))
  refine ⟨hp,Z₃,J₃,hTime,hF,hField,hJ₃,hUnit,hParallel,?_⟩
  intro a R hs V
  have hV : SmoothTensor ad V :=
    original_smooth_scalar_mul_tensor E J _ hφInv 0 a.val.val a.val.property.1
  obtain ⟨ζ,hζ,hDζ⟩ := hPull V hV
  have hBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : X, ‖ζ y‖ ≤ M := by
    obtain ⟨D,hD,hBd⟩ :=
      OriginalASDNativeAdjointJetsAreBoundedOnTheActualCompletedCompactBody.the_actual_orbifold_adjoint_tensor_has_every_metric_unit_jet_bound_on_the_completed_body
        S hS 0 a.val.val a.val.property.1 a.property R 0
    refine ⟨(Real.exp (-S.delta e * tm.val))⁻¹ * D, by positivity, ?_⟩
    intro y
    have h : ‖a.val.val (q y) 0‖ ≤ D := by
      by_cases hq : (q y).val ∈ originalCompletionCompactBody disk R
      · have hz := congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g
          Aref Dref a.val.val a.val.property.1 0 (q y)) 0
        rw [AdjointHigherCovariantJets.smoothJetTensor_zero] at hz
        exact (congrArg norm hz).trans_le ((hBd (q y) hq).2 0 (fun i => Fin.elim0 i))
      rw [hs (q y) hq]
      simpa using hD.le
    rw [hζ,hNormRead]
    change ‖(φ (q y))⁻¹ • a.val.val (q y) 0‖ ≤ _
    rw [norm_smul, hTime, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hDsq (y : X) : (∑ i : Fin 3, ‖D₃ ζ y (frame y i)‖ ^ 2) ≤ ‖grad V (q y)‖ ^ 2 := by
    let Q := q y
    let U : (Tan Q) [×1]→L[ℝ] Adj Q :=
      AdjointHigherCovariantJets.smoothJetTensor E J g A DA V hV 1 Q
    have hU (v : Fin 1 → Tan Q) :
        U v = CovariantSobolev.jetAt ad g DA.val V 1 Q v :=
      congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A DA V hV 1 Q) v
    have hread : ‖grad V Q‖ = ‖CFCMetricReadout.originalTensorReadout
        (V := Adj) (p := 1) ad g Q b U‖ := by
      dsimp only [grad]
      rw [LinearIsometryEquiv.norm_map]
      exact congrArg norm (original_unweighted_native_smooth_jet_is_original_CFC_readout
        E J g A DA 0 V hV 1 Q)
    rw [hread]
    refine le_trans (le_of_eq ?_) (hFrame y U)
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hDζ, hNormRead, hU, actual_scalar_first_jet_is_native_derivative E J g A DA]
    rfl
  have hNormCoef (p : P) (x : (Tan p) [×0]→L[ℝ] Adj p) :
      ‖CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g p b x‖ = ‖x 0‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    refine (CFCMetricReadout.originalTensorReadout_norm_sq (V := Adj) ad g p b
      (CFCMetricReadout.originalMetricONB g p) x).trans ?_
    letI : Unique (Fin 0 → Fin 4) := ⟨⟨fun i => Fin.elim0 i⟩,fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    exact congrArg (fun v : Fin 0 → Tan p => ‖x v‖ ^ 2) (Subsingleton.elim _ _)
  have hDiff (y : X) (d : ℝ) : ‖ζ y - d • J₃ y‖ = ‖coef V (q y) - d • coef j (q y)‖ := by
    obtain ⟨Q,hQ⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E e (z y) (hp y)
    rw [hζ,hJ₃]
    dsimp only [read,coef]
    rw [hQ,hQ,← map_smul,← map_sub,idColor.norm_map,← map_smul,← map_sub,Q.norm_map,
      ← map_smul (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g (q y) b),
      ← map_sub (CFCMetricReadout.originalTensorReadout (V := Adj) (p := 0) ad g (q y) b),hNormCoef]
    rfl
  have hInner (y : X) : ⟪ζ y,J₃ y⟫_ℝ = ⟪coef V (q y),coef j (q y)⟫_ℝ := by
    have h := congrArg (fun x : ℝ => x ^ 2) (hDiff y 1)
    rw [one_smul,one_smul,norm_sub_sq_real,norm_sub_sq_real] at h
    have he₁ : ‖ζ y‖ = ‖coef V (q y)‖ := by rw [hζ,hNormRead]; exact (hNormCoef _ _).symm
    have he₂ : ‖J₃ y‖ = ‖coef j (q y)‖ := by rw [hJ₃,hNormRead]; exact (hNormCoef _ _).symm
    rw [he₁,he₂] at h
    linarith only [h]
  refine ⟨ζ,hζ,hBound,hDζ,hDsq,hInner,hDiff,?_⟩
  intro b₀ hb hsmall hsize hGrad m I₀ I₁ I₄
  let out : NativeField L := fun y => (0, -D₃ ζ y)
  let vals := fieldCoordinates L ν z₀ out
  have hcont : Continuous vals := by
    have hc := smoothNativeField_coordinates_continuous L hν.ne' z₀
      (nativeConeExtendedHessian L hν.ne' z₀ Z₃.val Z₃.property.1 Z₃.property.2 (ζ,0))
    rw [nativeConeExtendedHessian_gauge] at hc
    exact hc
  have hex (y : X) : extendedInner L ν z₀ y (out y) (out y) =
      ∑ i : Fin 3, ‖D₃ ζ y (frame y i)‖ ^ 2 := by
    rw [extendedInner,coloredCometric_frame L hν.ne']
    change ⟪(0 : HilbertSU2),0⟫_ℝ +
      (∑ i : Fin 3, ⟪-(D₃ ζ y (frame y i)),-(D₃ ζ y (frame y i))⟫_ℝ) = _
    simp only [real_inner_self_eq_norm_sq,norm_neg,norm_zero,zero_pow (Nat.succ_ne_zero _),zero_add]
  have hsums (y : X) : ‖vals y‖ ^ 2 = ∑ i : Fin 3, ‖D₃ ζ y (frame y i)‖ ^ 2 := by
    change ‖fiberCoordinates L ν z₀ y (out y)‖ ^ 2 = _
    rw [fiberCoordinates_norm_sq L hν.ne',hex]
  have hmem : NativeMemL2 L ν z₀ out := by
    refine hGrad.of_le hcont.aestronglyMeasurable (Eventually.of_forall ?_)
    intro y
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    exact (hsums y).trans_le (hDsq y)
  have hI₁ : Integrable (fun y => ∑ i : Fin 3, ‖D₃ ζ y (frame y i)‖ ^ 2) mvol := by
    simp_rw [← hsums]
    exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mp hmem
  have hI₄ : I₁ ≤ I₄ := integral_mono hI₁
    ((memLp_two_iff_integrable_sq_norm hGrad.aestronglyMeasurable).mp hGrad) hDsq
  obtain ⟨M,hM,hm⟩ := hBound
  have hsize' : ∀ᵐ y ∂mvol, (∑ i : Fin 3, ‖F y (frame y i)‖ ^ 2) ≤ b₀ ^ 2 := by
    filter_upwards [hsize] with y hy
    exact (hField y).trans hy
  have hg := removeMeasuredMean S z₀ hν C hAll e ζ J₃ Z₃.val Z₃.property.1 hmem
    ⟨M,hM,fun y _ => hm y⟩ hUnit hParallel b₀ hb hsmall hsize'
  let m' := (∫ y, ⟪ζ y,J₃ y⟫_ℝ ∂mvol) / mvol.real Set.univ
  change Integrable (fun y => ‖ζ y - m' • J₃ y‖ ^ 2) mvol ∧
    (∫ y, ‖ζ y - m' • J₃ y‖ ^ 2 ∂mvol) ≤
      4 * C ^ 2 * (∫ y, extendedInner L ν z₀ y (out y) (out y) ∂mvol) at hg
  have hmode : m' = m := by unfold m' m; simp_rw [hInner]; rfl
  simp_rw [hmode,hDiff,hex] at hg
  exact ⟨hg.1,hI₁,hg.2,hI₄,hg.2.trans (mul_le_mul_of_nonneg_left hI₄ (by positivity))⟩

end KnotHolonomy.ProofExecution20261113.OriginalActualSpatialCoulombSlicesHaveTheirSameAngularGap
