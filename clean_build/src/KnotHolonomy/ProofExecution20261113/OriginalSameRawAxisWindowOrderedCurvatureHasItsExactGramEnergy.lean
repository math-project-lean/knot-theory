import KnotHolonomy.ProofExecution20261113.OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity
import KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open PhysicalTangentMetric PhysicalTangent
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 1800000

namespace KnotHolonomy.ProofExecution20261113.OriginalSameRawAxisWindowOrderedCurvatureHasItsExactGramEnergy

universe u w

private abbrev B2816AxisGram := Matrix (Fin 4) (Fin 4) ℝ
private abbrev B2816AdjointModel := ASDAdjoint.AdjointModel
open private original_cone_volume_density_contDiff from
  KnotHolonomy.ProofExecution20261113.OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures
open private literalCoverGram density_eq_scaled_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores
open private bilinear_slots coordinate_sum axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open private pair_eta from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

/-- An orthonormal column change expresses the inverse of the literal chart Gram. -/
theorem inverse_raw_gram_of_orthonormal_columns (G P : B2816AxisGram)
    (h : Pᵀ * (G * P) = 1) : G⁻¹ = P * Pᵀ := by
  have hd' : P.det ≠ 0 := by
    intro he
    have heq := congrArg Matrix.det h
    simp only [Matrix.det_mul, Matrix.det_transpose, he, mul_zero, Matrix.det_one,
      zero_ne_one] at heq
  have hd : IsUnit Pᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hd'
  have hGP : G * P = (Pᵀ)⁻¹ := by
    calc
      G * P = 1 * (G * P) := (Matrix.one_mul _).symm
      _ = ((Pᵀ)⁻¹ * Pᵀ) * (G * P) := by rw [Matrix.nonsing_inv_mul _ hd]
      _ = (Pᵀ)⁻¹ * (Pᵀ * (G * P)) := Matrix.mul_assoc _ _ _
      _ = (Pᵀ)⁻¹ := by rw [h, Matrix.mul_one]
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_assoc, hGP, Matrix.nonsing_inv_mul _ hd]


private abbrev Pair := Fin 4 × Fin 4

private abbrev coeff (P : B2816AxisGram) (a b : Pair) : ℝ :=
  P a.1 b.1 * P a.2 b.2

private theorem squared_sum_expand {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : B2816AxisGram) (F : Pair → H) (j : Pair) :
    ‖∑ a : Pair, (coeff P a j) • F a‖ ^ 2 =
      ∑ a : Pair, ∑ b : Pair,
        (coeff P a j * coeff P b j) * inner ℝ (F a) (F b) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro a _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [real_inner_smul_left, real_inner_smul_right]
  ring


private theorem paired_coeff_sum (P : B2816AxisGram) (a b : Pair) :
    (∑ j : Pair, coeff P a j * coeff P b j) =
      (P * Pᵀ) a.1 b.1 * (P * Pᵀ) a.2 b.2 := by
  simp only [Fintype.sum_prod_type, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, (P a.1 i * P b.1 i) * (P a.2 j * P b.2 j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [coeff]
      ring
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]


/-- This is the ordered tensor square. The factor two is B1854's literal half. -/
private theorem ordered_four_rows_eq_full_gram_sum
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G P : B2816AxisGram) (F : Fin 4 → Fin 4 → H) (hCols : Pᵀ * (G * P) = 1) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      ‖∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b‖ ^ 2) =
        ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
          (G⁻¹ i k * G⁻¹ j l) * inner ℝ (F i j) (F k l) := by
  let f : Pair → H := fun a => F a.1 a.2
  have hi := inverse_raw_gram_of_orthonormal_columns G P hCols
  calc
    _ = ∑ j : Pair, ‖∑ a : Pair, (coeff P a j) • f a‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, coeff, f]
    _ = ∑ j : Pair, ∑ a : Pair, ∑ b : Pair,
          (coeff P a j * coeff P b j) * inner ℝ (f a) (f b) :=
      Finset.sum_congr rfl (fun j _ => squared_sum_expand P f j)
    _ = ∑ a : Pair, ∑ j : Pair, ∑ b : Pair,
          (coeff P a j * coeff P b j) * inner ℝ (f a) (f b) := Finset.sum_comm
    _ = ∑ a : Pair, ∑ b : Pair, ∑ j : Pair,
          (coeff P a j * coeff P b j) * inner ℝ (f a) (f b) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ a : Pair, ∑ b : Pair,
          (G⁻¹ a.1 b.1 * G⁻¹ a.2 b.2) * inner ℝ (f a) (f b) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_mul, paired_coeff_sum, ← hi]
    _ = _ := by
      simp only [Fintype.sum_prod_type, f]

/-- Specialize to the actual inherited adjoint norm, and unfold the original B1854 half. -/
theorem ordered_four_rows_eq_twice_metricTwoSquare (G P : B2816AxisGram)
    (F : Fin 4 → Fin 4 → B2816AdjointModel) (hCols : Pᵀ * (G * P) = 1) :
    (∑ i : Fin 4, ∑ j : Fin 4,
      ‖∑ a : Fin 4, ∑ b : Fin 4, (P a i * P b j) • F a b‖ ^ 2) =
        2 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare G⁻¹ F := by
  letI : InnerProductSpace ℝ B2816AdjointModel :=
    ASDAdjoint.instInnerProductSpaceRealSubtypeFrobeniusEndMemSubmoduleAdjointFiber SU2Model
  rw [ordered_four_rows_eq_full_gram_sum G P F hCols]
  unfold _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]


/-- The decision procedure is irrelevant only on the original Fin equality proof type. -/
private theorem actualFinDecisionCongruence {n : Nat} (a b : DecidableEq (Fin n)) : a = b :=
  funext fun i => funext fun j => Subsingleton.elim _ _

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1800000 in
/-- Pointwise change of native chart basis on one genuine off-axis point; no window, raw measure or null fallback is needed here. -/
private theorem same_off_axis_lift_has_its_ordered_inverse_gram :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
    letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : MeasurableSpace M := borel M;
    letI := Classical.propDecidable;
    let E := S.bundle;
    let g := S.metricData.metric;
    let Z := Model 4;
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let T := ASDClosedGraph.TwoForm E;
    let VRead := CovariantSobolev.JetValue
      (n := 4) (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 2 0;
    let read : T → M → VRead := fun F => CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
      (fun p => (F p).toContinuousMultilinearMap);
    let ordered := fun (F : T) (p : M) => ‖read F p‖ ^ 2;
    S.GeometryConditions →
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s;
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
      let b := S.metricData.surfaceMetrics s;
      let α := S.metricData.normalConnections s;
      let Γ := fun x : U₀ => literalCoverGram ν b α x.val;
      let Fcov := fun (F : T) (x : U₀) (i j : Fin 4) =>
        C.fiberIsometry x (F (ASDAdjoint.coverPoint ν C.chart x)
          ![ASDAdjoint.coverTangent ν C.chart x (d i),
            ASDAdjoint.coverTangent ν C.chart x (d j)]);
      let chartHalf := fun (F : T) (x : U₀) =>
        _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare
          (letI : DecidableEq (Fin 4) := instDecidableEqFin 4; (Γ x)⁻¹) (Fcov F x);
      ∀ (x : U₀) (F : T),
        ordered F (ASDAdjoint.coverPoint ν C.chart x) = 2 * chartHalf F x := by
  classical
  intro K disk ν omega S G M
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E g Z d T VRead read ordered hGeom s C U₀ b α Γ Fcov chartHalf x F
  let p := ASDAdjoint.coverPoint ν C.chart x
  have hNorm :=
    OriginalASDNormalCoverHasItsActualSmoothMetricDensity.the_same_original_normal_cover_metric_extends_with_its_positive_physical_density S hGeom s
  have hTangent := same_original_normal_cover_tangent_equiv G ν S.metricData hGeom.metric s
  rw [← hGeom.atlasReduction.1 s] at hTangent
  obtain ⟨et,het⟩ := hTangent x
  let B := CFCMetricReadout.originalMetricONB g p
  let w : Fin 4 → TangentSpace (𝓡 4) p := fun i => toNative g p (B i)
  let P : B2816AxisGram := fun i j => (et.symm (w j)).ofLp i
  let iso := C.fiberIsometry x
  letI : InnerProductSpace ℝ B2816AdjointModel :=
    ASDAdjoint.instInnerProductSpaceRealSubtypeFrobeniusEndMemSubmoduleAdjointFiber SU2Model
  have hPublicFin4Decision :
      (fun i j : Fin 4 => Classical.propDecidable (i = j)) = instDecidableEqFin 4 :=
    actualFinDecisionCongruence _ _
  have hNativeAxis (i : Fin 4) : d i = axis i := by
    change
      (letI : DecidableEq (Fin 4) := fun a b => Classical.propDecidable (a = b);
        EuclideanSpace.single i (1 : ℝ)) =
      (letI : DecidableEq (Fin 4) := instDecidableEqFin 4; EuclideanSpace.single i (1 : ℝ))
    exact congrArg
      (fun I : DecidableEq (Fin 4) => (letI := I; EuclideanSpace.single i (1 : ℝ)))
      hPublicFin4Decision
  have hw (j : Fin 4) : w j = ∑ i : Fin 4, P i j • et (d i) := by
    calc
      w j = et (et.symm (w j)) := (et.apply_symm_apply _).symm
      _ = et (∑ i : Fin 4, P i j • d i) :=
        congrArg et (by simpa only [P, hNativeAxis] using (coordinate_sum (et.symm (w j))).symm)
      _ = _ := by simp only [map_sum, map_smul]
  have hChartGram (i j : Fin 4) :
      Γ x i j = g.tensor p (et (d i)) (et (d j)) := by
    rw [hNativeAxis i, hNativeAxis j, het (axis i), het (axis j)]
    exact (hNorm.2.2.2.2.1 x (axis i) (axis j)).symm
  have hOrth (i j : Fin 4) :
      g.tensor p (w i) (w j) = (1 : B2816AxisGram) i j := by
    change inner ℝ (B i) (B j) = _
    rw [Matrix.one_apply]
    exact (orthonormal_iff_ite.mp B.orthonormal) i j
  have hCols : Pᵀ * (Γ x * P) = 1 := by
    ext i j
    rw [← hOrth i j, hw i, hw j]
    simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul, hChartGram]
    first
    | apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b₁ _
      ring
      done
    | rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b₁ _
      ring
  have hSlots (i j : Fin 4) :
      iso (F p ![w i,w j]) =
        ∑ a : Fin 4, ∑ b₁ : Fin 4, (P a i * P b₁ j) • Fcov F x a b₁ := by
    change iso ((F p).toContinuousMultilinearMap ![w i,w j]) = _
    rw [hw i, hw j, bilinear_slots]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro b₁ _
    rw [map_smul]
    dsimp only [Fcov]
    rw [het (d a), het (d b₁)] <;> rfl
  have hRead :
      ordered F p = ∑ a : Fin 2 → Fin 4, ‖F p (w ∘ a)‖ ^ 2 := by
    dsimp only [ordered]
    rw [show read F p = CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber E) (p := 2) ASDAdjoint.AdjointModel g p
      ASDDomains.coefficientBasis (F p).toContinuousMultilinearMap from
        unweighted_tensor_readout ASDDomains.coefficientBasis g
          (fun q => (F q).toContinuousMultilinearMap) p]
    let value : EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin (Module.finrank ℝ ASDAdjoint.AdjointModel)) :=
      CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := 2)
        ASDAdjoint.AdjointModel g p ASDDomains.coefficientBasis (F p).toContinuousMultilinearMap
    let normUsing (D : DecidableEq (Fin 2)) : ℝ :=
      letI : DecidableEq (Fin 2) := D
      ‖value‖ ^ 2
    have normTransport :
        normUsing (fun i j => Classical.propDecidable (i = j)) = normUsing (instDecidableEqFin 2) :=
      congrArg normUsing (actualFinDecisionCongruence _ _)
    refine normTransport.trans ?_
    exact CFCMetricReadout.originalTensorReadout_norm_sq ASDAdjoint.AdjointModel g p
      ASDDomains.coefficientBasis B (F p).toContinuousMultilinearMap
  let ee : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
    ⟨fun a => (a 0,a 1), fun ij => ![ij.1,ij.2], pair_eta, fun _ => rfl⟩
  change ordered F p = _
  rw [hRead]
  calc
    _ = ∑ a : Fin 2 → Fin 4, ‖F p ![w (a 0), w (a 1)]‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      change ‖F p (w ∘ a)‖ ^ 2 =
        ‖F p ![(w ∘ a) 0,(w ∘ a) 1]‖ ^ 2
      rw [pair_eta]
    _ = ∑ ij : Fin 4 × Fin 4, ‖F p ![w ij.1,w ij.2]‖ ^ 2 :=
      ee.sum_comp (fun ij => ‖F p ![w ij.1,w ij.2]‖ ^ 2)
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ‖iso (F p ![w i,w j])‖ ^ 2 := by
      simp only [Fintype.sum_prod_type, LinearIsometryEquiv.norm_map]
    _ = _ := by
      simp only [hSlots, chartHalf]
      exact ordered_four_rows_eq_twice_metricTwoSquare (Γ x) P (Fcov F x) hCols


private abbrev b2816ClassicalFinDecision : DecidableEq (Fin 4) :=
  fun i j => Classical.propDecidable (i = j)

private def b2816MatrixDetUsing (d : DecidableEq (Fin 4)) (G : B2816AxisGram) : ℝ :=
  letI : DecidableEq (Fin 4) := d
  Matrix.det G

private def b2816MatrixInvUsing (d : DecidableEq (Fin 4)) (G : B2816AxisGram) : B2816AxisGram :=
  letI : DecidableEq (Fin 4) := d
  G⁻¹

private theorem b2816ClassicalAndNativeDecisionsAgree :
    b2816ClassicalFinDecision = (instDecidableEqFin 4 : DecidableEq (Fin 4)) :=
  funext fun _ => funext fun _ => Subsingleton.elim _ _

private theorem b2816DetOriginalClassicalEqNative (G : B2816AxisGram) :
    (letI := Classical.propDecidable; Matrix.det G) = Matrix.det G :=
  congrArg (fun d => b2816MatrixDetUsing d G) b2816ClassicalAndNativeDecisionsAgree

private theorem b2816InvOriginalClassicalEqNative (G : B2816AxisGram) :
    (letI := Classical.propDecidable; (G⁻¹ : B2816AxisGram)) = G⁻¹ :=
  congrArg (fun d => b2816MatrixInvUsing d G) b2816ClassicalAndNativeDecisionsAgree

private theorem b2816HalfOriginalClassicalEqNative (G : B2816AxisGram)
    (F : Fin 4 → Fin 4 → B2816AdjointModel) :
    (letI := Classical.propDecidable;
      _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare G⁻¹ F) =
    _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare G⁻¹ F :=
  congrArg (fun H =>
    _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare H F)
    (b2816InvOriginalClassicalEqNative G)

private theorem centered_same_source_compare_classical_half
    {Z X P : Type*} (coord : Z → X) (U₀ : Set X) (p : U₀ → P)
    (rows : U₀ → Fin 4 → Fin 4 → B2816AdjointModel)
    (Γ : Z → B2816AxisGram) (energy : P → ℝ) (fallback : P)
    (hNative : ∀ (z : Z) (hz : coord z ∈ U₀),
      energy (p ⟨coord z,hz⟩) =
        2 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare
          (b2816MatrixInvUsing (instDecidableEqFin 4) (Γ z)) (rows ⟨coord z,hz⟩)) :
    letI := Classical.propDecidable
    let q := fun z : Z => if hz : coord z ∈ U₀ then p ⟨coord z,hz⟩ else fallback
    let Fcov := fun (z : Z) (i j : Fin 4) =>
      if hz : coord z ∈ U₀ then rows ⟨coord z,hz⟩ i j else 0
    ∀ (z : Z), coord z ∈ U₀ →
      energy (q z) = 2 *
        _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare
          (Γ z)⁻¹ (Fcov z) := by
  classical
  intro q Fcov z hz
  let x : U₀ := ⟨coord z,hz⟩
  have hq : q z = p x := dite_eq_left hz
  have hf : Fcov z = rows x := by
    funext i j
    exact dite_eq_left hz
  let native := fun f : Fin 4 → Fin 4 → B2816AdjointModel =>
    _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare
      (b2816MatrixInvUsing (instDecidableEqFin 4) (Γ z)) f
  have hNativeAt : energy (p x) = 2 * native (rows x) := hNative z hz
  have hClassicalHalf :
      (letI := Classical.propDecidable;
        _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare
          (Γ z)⁻¹ (Fcov z)) = native (Fcov z) :=
    b2816HalfOriginalClassicalEqNative (Γ z) (Fcov z)
  calc
    energy (q z) = energy (p x) := congrArg energy hq
    _ = 2 * native (rows x) := hNativeAt
    _ = 2 * native (Fcov z) := congrArg (fun a => 2 * native a) hf.symm
    _ = _ := congrArg (fun a : ℝ => 2 * a) hClassicalHalf.symm

def ExpectedWholeB2816 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
    letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : MeasurableSpace M := borel M;
    letI := Classical.propDecidable;
    let E := S.bundle;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Z := Model 4;
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let T := ASDClosedGraph.TwoForm E;
    let VRead := CovariantSobolev.JetValue
      (n := 4) (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 2 0;
    let read : T → M → VRead := fun F => CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
      (fun p => (F p).toContinuousMultilinearMap);
    let ordered := fun (F : T) (p : M) => ‖read F p‖ ^ 2;
    0 < ν → S.GeometryConditions →
    ∀ (s : Completion.Surface disk) (R r : ℝ),
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
      let c := C.chart.chart.symm (Completion.surfaceMap disk s);
      let coord := fun z : Z => c + z;
      let D := coord ⁻¹' U;
      let D₀ := coord ⁻¹' U₀;
      let Φ := ASDGeometry.uniformizingMap G ν C.chart;
      let b := S.metricData.surfaceMetrics s;
      let α := S.metricData.normalConnections s;
      let Γ : Z → Matrix (Fin 4) (Fin 4) ℝ := fun z => literalCoverGram ν b α (coord z);
      let d₀ := fun z : Z => originalConeVolumeDensity ν b (coord z);
      0 < R → R < Real.pi → Metric.closedBall (0 : Z) R ⊆ D →
      0 < r → r < R/5 →
      ∃ (q₀ : M), q₀.val ∈ (Φ ∘ coord) '' Metric.ball (0 : Z) r ∧
        (∀ k : ℤ, ASDAdjoint.deckCoordinates ν k c = c) ∧
        (volume : Measure Z) (D \ D₀) = 0 ∧
        let q := fun z : Z =>
          if hz : coord z ∈ U₀ then ASDAdjoint.coverPoint ν C.chart ⟨coord z,hz⟩ else q₀;
        let Fcov := fun (F : T) (z : Z) (i j : Fin 4) =>
          if hz : coord z ∈ U₀ then
            let x : U₀ := ⟨coord z,hz⟩;
            C.fiberIsometry x (F (ASDAdjoint.coverPoint ν C.chart x)
              ![ASDAdjoint.coverTangent ν C.chart x (d i),
                ASDAdjoint.coverTangent ν C.chart x (d j)])
          else 0;
        let chartHalf := fun (F : T) (z : Z) => _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (Γ z)⁻¹ (Fcov F z);
        (∀ z, d₀ z = (ν : ℝ)⁻¹ * Real.sqrt (Matrix.det (Γ z))) ∧
        (∀ (F : T) (z : Z), z ∈ D₀ → ordered F (q z) = 2 * chartHalf F z) ∧
        ∀ t : ℝ, 0 < t → t ≤ 4*r →
          let Bt := Metric.ball (0 : Z) t;
          let Ω := (Subtype.val : M → Completion.Ambient disk) ⁻¹' ((Φ ∘ coord) '' Bt);
          let phys := ((volume : Measure Z).restrict Bt).withDensity
            (fun z => ENNReal.ofReal (d₀ z));
          IsOpen Ω ∧ Measure.map q phys = μ.restrict Ω ∧
          ∀ (F : T), MemLp (read F) 2 μ →
            ∀ (Y : Set M), MeasurableSet Y → Y ⊆ Ω →
              let coveringDensity := fun z : Z => Real.sqrt (Matrix.det (Γ z)) * chartHalf F z;
              let mass := ∫ z in Bt, (q ⁻¹' Y).indicator coveringDensity z;
              Integrable ((q ⁻¹' Y).indicator (chartHalf F)) phys ∧
              (∫ p in Y, ordered F p ∂μ) = (2 / (ν : ℝ)) * mass ∧
              ((∀ᵐ p ∂μ.restrict Y, ASDClosedGraph.selfDualPart E g F p = 0) →
                IntegrableOn (ASDClosedGraph.curvatureKappaDensity E g F) Y μ ∧
                (ν : ℝ)⁻¹ * mass =
                  4 * Real.pi ^ 2 * (∫ p in Y, ASDClosedGraph.curvatureKappaDensity E g F p ∂μ))

private def ExpectedCenteredNativePointwiseB2816 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
    letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : MeasurableSpace M := borel M;
    letI := Classical.propDecidable;
    let E := S.bundle;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Z := Model 4;
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let T := ASDClosedGraph.TwoForm E;
    let VRead := CovariantSobolev.JetValue
      (n := 4) (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 2 0;
    let read : T → M → VRead := fun F => CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
      (fun p => (F p).toContinuousMultilinearMap);
    let ordered := fun (F : T) (p : M) => ‖read F p‖ ^ 2;
    S.GeometryConditions →
    ∀ (s : Completion.Surface disk),
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
      let c := C.chart.chart.symm (Completion.surfaceMap disk s);
      let coord := fun z : Z => c + z;
      let D := coord ⁻¹' U;
      let D₀ := coord ⁻¹' U₀;
      let Φ := ASDGeometry.uniformizingMap G ν C.chart;
      let b := S.metricData.surfaceMetrics s;
      let α := S.metricData.normalConnections s;
      let Γ : Z → Matrix (Fin 4) (Fin 4) ℝ := fun z => literalCoverGram ν b α (coord z);
      let d₀ := fun z : Z => originalConeVolumeDensity ν b (coord z);
      ∀ (q₀ : M),
        let q := fun z : Z =>
          if hz : coord z ∈ U₀ then ASDAdjoint.coverPoint ν C.chart ⟨coord z,hz⟩ else q₀;
        let Fcov := fun (F : T) (z : Z) (i j : Fin 4) =>
          if hz : coord z ∈ U₀ then
            let x : U₀ := ⟨coord z,hz⟩;
            C.fiberIsometry x (F (ASDAdjoint.coverPoint ν C.chart x)
              ![ASDAdjoint.coverTangent ν C.chart x (d i),
                ASDAdjoint.coverTangent ν C.chart x (d j)])
          else 0;
        let chartHalf := fun (F : T) (z : Z) => _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (Γ z)⁻¹ (Fcov F z);
        ∀ (F : T) (z : Z), z ∈ D₀ → ordered F (q z) = 2 * chartHalf F z

set_option linter.style.haveILetI false in
private theorem b2816ActualCenteredNativePointwise :
    ExpectedCenteredNativePointwiseB2816.{u} := by
  classical
  intro K disk ν omega S G M
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E g μ Z d T VRead read ordered hGeom s C U U₀ c coord D D₀ Φ b α Γ d₀ q₀ q Fcov chartHalf
  intro F
  let p : U₀ → M := ASDAdjoint.coverPoint ν C.chart
  let nativeRows : U₀ → Fin 4 → Fin 4 → B2816AdjointModel := fun x i j =>
    C.fiberIsometry x (F (p x)
      ![ASDAdjoint.coverTangent ν C.chart x (d i),
        ASDAdjoint.coverTangent ν C.chart x (d j)])
  have hNativeCentered : ∀ (z : Z) (hz : coord z ∈ U₀),
      ordered F (p ⟨coord z,hz⟩) =
        2 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare
          (b2816MatrixInvUsing (instDecidableEqFin 4) (Γ z)) (nativeRows ⟨coord z,hz⟩) := by
    intro z hz
    have exactDonor := @same_off_axis_lift_has_its_ordered_inverse_gram.{u}
      K disk ν omega S hGeom s ⟨coord z,hz⟩ F
    set_option maxHeartbeats 120000 in
    run_tac
      let goal ← Lean.Elab.Tactic.getMainGoal
      let completed : Unit ← goal.withContext do
        let some d := (← Lean.getLCtx).findFromUserName? `exactDonor |
          throwError "missing inferred original native donor"
        let donorTgt ← Lean.Meta.withTransparency .reducible (Lean.Meta.whnf (← Lean.instantiateMVars d.type))
        let bt ← Lean.Meta.withTransparency .reducible (Lean.Meta.whnf (← Lean.instantiateMVars (← goal.getType)))
        let .const eqName eqLevels := bt.getAppFn |
          throwError "target must be the actual real equality"
        unless eqName == ``Eq && donorTgt.getAppFn == bt.getAppFn do
          throwError "native donor and target must both be original real equalities"
        let ar := donorTgt.getAppArgs
        let br := bt.getAppArgs
        unless ar.size == 3 && br.size == 3 && ar[0]! == br[0]! do
          throwError "native donor and target equality carriers are not literal equalities on the same real field"
        let eq := bt.getAppFn
        let ty := br[0]!
        let leftGoal ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp3 eq ty br[1]! ar[1]!)
        let rightGoal ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp3 eq ty ar[2]! br[2]!)
        let tr := Lean.mkConst ``Eq.trans eqLevels
        let qr := Lean.mkAppN tr #[ty, br[1]!, ar[1]!, ar[2]!, leftGoal, Lean.mkFVar d.fvarId]
        goal.assign (Lean.mkAppN tr #[ty, br[1]!, ar[2]!, br[2]!, qr, rightGoal])
        Lean.Elab.Tactic.replaceMainGoal [leftGoal.mvarId!, rightGoal.mvarId!]
        Lean.logInfo "B2816_R14_TYPED_NATIVE_EQ_TRANS_TWO_REAL_OBLIGATIONS_CREATED"
      pure ()
    · run_tac Lean.logInfo "B2816_R14_LEFT_ACTUAL_WEIGHTED_TENSOR_RECONCILIATION_BEGIN"
      set_option maxHeartbeats 220000 in rfl
    · run_tac Lean.logInfo "B2816_R14_RIGHT_ACTUAL_INVERSE_AND_TANGENT_ROWS_RECONCILIATION_BEGIN"
      delta b2816MatrixInvUsing
      set_option maxHeartbeats 220000 in rfl
  exact centered_same_source_compare_classical_half coord U₀ p nativeRows Γ (ordered F) q₀ hNativeCentered

/-- The unweighted ordered density on a measurable target subset pulls back through the 
actual chart measure, with the factor two coming from the checked pointwise contraction. -/
private theorem pullback_ordered_integral_of_actual_chart_map
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (src : Measure X) (q : X → Y)
    (Ω A : Set Y) (hA : MeasurableSet A) (hAΩ : A ⊆ Ω)
    (e : Y → ℝ) (half : X → ℝ)
    (hE : Integrable e μ) (hq : AEMeasurable q src) (hpush : Measure.map q src = μ.restrict Ω)
    (hPoint : ∀ᵐ x ∂src, e (q x) = 2 * half x) :
    Integrable ((q ⁻¹' A).indicator half) src ∧
      (∫ p in A, e p ∂μ) = 2 * ∫ x, (q ⁻¹' A).indicator half x ∂src := by
  have hMap : Integrable (A.indicator e) (Measure.map q src) := by
    rw [hpush]
    exact (hE.indicator hA).integrableOn
  have hSrc : Integrable ((A.indicator e) ∘ q) src := hMap.comp_aemeasurable hq
  have hAE : ((A.indicator e) ∘ q) =ᵐ[src]
      fun x => (2 : ℝ) * (q ⁻¹' A).indicator half x := by
    filter_upwards [hPoint] with x hx
    by_cases hxA : q x ∈ A
    · simp [Function.comp_apply,hxA,hx]
    · simp [Function.comp_apply,hxA]
  refine ⟨?_,?_⟩
  · have hs := (hSrc.congr hAE).const_mul (1/2 : ℝ)
    simpa only [← mul_assoc, show (1/2 : ℝ) * 2 = 1 by norm_num, one_mul] using hs
  · calc
      _ = ∫ p, A.indicator e p ∂(μ.restrict Ω) := by
        rw [integral_indicator hA, Measure.restrict_restrict hA, Set.inter_eq_left.mpr hAΩ]
      _ = ∫ x, ((A.indicator e) ∘ q) x ∂src := by
        rw [← hpush]
        exact integral_map hq hMap.aestronglyMeasurable
      _ = _ := by rw [integral_congr_ae hAE, integral_const_mul]

private theorem remove_actual_degree_density_from_half_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (A : Set X)
    (h ρ d : X → ℝ) (k : ℝ) (hk : 0 ≤ k) (hρ : ∀ x, 0 ≤ ρ x)
    (hd : Measurable d) (hScale : ∀ x, d x = k * ρ x) :
    (∫ x, A.indicator h x ∂(μ.withDensity (fun x => ENNReal.ofReal (d x)))) =
      k * ∫ x, A.indicator (fun x => ρ x * h x) x ∂μ := by
  have hMeas : Measurable (fun x => ENNReal.ofReal (d x)) := hd.ennreal_ofReal
  have hTop : ∀ᵐ x ∂μ, ENNReal.ofReal (d x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hMeas.aemeasurable hTop, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hNonneg : 0 ≤ d x := by rw [hScale]; exact mul_nonneg hk (hρ x)
  rw [ENNReal.toReal_ofReal hNonneg, hScale, smul_eq_mul]
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
    ring
  · simp [hx]


private def ExpectedTypedActualNativeAxisWindowMeasureB2816 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace M := borel M;
    letI := Classical.propDecidable;
    let E := S.bundle;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Z := Model 4;
    0 < ν → S.GeometryConditions →
    ∀ (s : Completion.Surface disk) (R r : ℝ),
      let C := S.atlas.charts s;
      let U := ASDGeometry.uniformizingSource G ν C.chart;
      let U₀ := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
      let c := C.chart.chart.symm (Completion.surfaceMap disk s);
      let coord := fun z : Z => c + z;
      let D := coord ⁻¹' U;
      let D₀ := coord ⁻¹' U₀;
      let Φ := ASDGeometry.uniformizingMap G ν C.chart;
      let b := S.metricData.surfaceMetrics s;
      let d₀ := fun z : Z => originalConeVolumeDensity ν b (coord z);
      0 < R → R < Real.pi → Metric.closedBall (0 : Z) R ⊆ D →
      0 < r → r < R/5 →
      ∃ (q₀ : M), q₀.val ∈ (Φ ∘ coord) '' Metric.ball (0 : Z) r ∧
        (∀ k : ℤ, ASDAdjoint.deckCoordinates ν k c = c) ∧
        (volume : Measure Z) (D \ D₀) = 0 ∧
        let q := fun z : Z =>
          if hz : coord z ∈ U₀ then ASDAdjoint.coverPoint ν C.chart ⟨coord z,hz⟩ else q₀;
        (∀ (z : Z) (hz : z ∈ D₀), q z = ASDAdjoint.coverPoint ν C.chart ⟨coord z,hz⟩) ∧
        ∀ t : ℝ, 0 < t → t ≤ 4*r →
          let Bt := Metric.ball (0 : Z) t;
          let Ω := (Subtype.val : M → Completion.Ambient disk) ⁻¹' ((Φ ∘ coord) '' Bt);
          let phys := ((volume : Measure Z).restrict Bt).withDensity
            (fun z => ENNReal.ofReal (d₀ z));
          IsOpen Ω ∧ Measure.map q phys = μ.restrict Ω ∧
          AEMeasurable q phys ∧ (∀ᵐ z ∂phys, z ∈ D₀ ∧ z ∈ Bt)

/-- Typed projection ABI for the identical original AGY94 physical q and its retained window. -/
private theorem actual_axis_window_keeps_its_native_same_q_measure_data :
    ExpectedTypedActualNativeAxisWindowMeasureB2816.{u} := by
  classical
  intro K disk ν omega S G M
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace M := borel M
  intro E g μ Z hν hGeom s R r C U U₀ c coord D D₀ Φ b d₀ hR hRπ hClosed hr hSmall
  have hAxis :=
    (OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures.the_same_original_ordinary_and_axis_windows_have_their_nested_physical_measures
      S hν hGeom).2 s R r hR hRπ hClosed hr hSmall
  let q₀ := hAxis.choose
  have hAxisEvidence := hAxis.choose_spec
  have hWindow := hAxisEvidence.2.2.2
  refine ⟨q₀,hAxisEvidence.1,hAxisEvidence.2.1,hAxisEvidence.2.2.1,?_⟩
  intro q
  refine ⟨?_,?_⟩
  · intro z hz
    have hChartMem : coord z ∈ U₀ := hz
    exact dite_eq_left hChartMem
  intro t ht htmax Bt Ω phys
  have hDensityExists := hWindow.2.2.2.2.2.2.2.2.2.2.2.2
  have hScale := hDensityExists.choose_spec.2.2.2
  have hAtT := hScale t ht htmax
  have hΩ : IsOpen Ω := hAtT.2.1
  let ρNative := hDensityExists.choose
  let physOld : Measure Z :=
    ((volume : Measure Z).withDensity (fun z => ENNReal.ofReal (ρNative z))).restrict Bt
  have hEq : physOld = phys := hAtT.2.2.2.2.2.1
  have hq : AEMeasurable q physOld := hAtT.2.2.2.2.2.2.2.1
  have hoff : ∀ᵐ z ∂physOld, z ∈ D₀ ∧ z ∈ Bt := hAtT.2.2.2.2.2.2.2.2.1
  have hpush : Measure.map q physOld = μ.restrict Ω := hAtT.2.2.2.2.2.2.2.2.2
  refine ⟨hΩ, (congrArg (Measure.map q) hEq).symm.trans hpush, ?_, ?_⟩
  · exact (congrArg (fun m : Measure Z => AEMeasurable q m) hEq).mp hq
  · exact (congrArg (fun m : Measure Z => ∀ᵐ z ∂m, z ∈ D₀ ∧ z ∈ Bt) hEq).mp hoff

private theorem b2816DensityOriginalClassicalEqNative (ν : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (α : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    originalConeVolumeDensity ν b z =
      (ν : ℝ)⁻¹ * Real.sqrt (letI := Classical.propDecidable; Matrix.det (literalCoverGram ν b α z)) :=
  (congrFun (density_eq_scaled_gram ν b α) z).trans <|
    congrArg (fun d : ℝ => (ν : ℝ)⁻¹ * Real.sqrt d)
      (b2816DetOriginalClassicalEqNative (literalCoverGram ν b α z)).symm

private def ExpectedActualOriginalFiniteAndPointwiseSignedRows : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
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
  let μ := S.measure;
  let ad := ASDAdjoint.AdjointModel;
  let Tan := TangentSpace (𝓡 4) (M := P);
  0 < ν → S.GeometryConditions →
  let TForm := ASDClosedGraph.TwoForm E;
  let Tensor := ASDAdjoint.CovariantTensor E;
  let VRead := CovariantSobolev.JetValue (n := 4) (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 2 0;
  let read : TForm → P → VRead := fun F => CovariantWeakSobolev.weightedTensor ad g
    ASDDomains.coefficientBasis (fun _ => 1) (fun q => (F q).toContinuousMultilinearMap);
  let Energy := fun (F : TForm) (q : P) => ‖read F q‖ ^ 2;
  let Kappa := ASDClosedGraph.curvatureKappaDensity E g;
  let ASD := fun (F : TForm) => ∀ᵐ q ∂μ, ASDClosedGraph.selfDualPart E g F q = 0;
  let Finite := fun (F : TForm) => MemLp (read F) 2 μ;
  let Repr := ASDClosedGraph.OriginalCurvatureRepresents E J S.atlas g μ S.reference Dref S.order;
  let Relation := ASDClosedGraph.OriginalKappaRelation E J S.atlas g μ S.reference Dref S.order;
  (∀ (F : TForm) (q : P), ASDClosedGraph.selfDualPart E g F q = 0 →
    Kappa F q = Energy F q / (8 * Real.pi ^ 2)) ∧
  (∀ (F : TForm), Finite F → Integrable (Energy F) μ)

set_option linter.style.haveILetI false in
private theorem b2816ActualOriginalFiniteAndPointwiseSignedRows :
    ExpectedActualOriginalFiniteAndPointwiseSignedRows.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) := FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) := FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref μ ad Tan hν hGeom TForm Tensor VRead read Energy Kappa ASD Finite Repr Relation
  have hNative :=
    OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa.the_same_original_weak_curvature_has_its_native_finite_energy_and_kappa
      S hν hGeom
  have hSigned : ∀ (F : TForm) (q : P), ASDClosedGraph.selfDualPart E g F q = 0 →
      Kappa F q = Energy F q / (8 * Real.pi ^ 2) := hNative.1
  have hFinite : ∀ F : TForm, Finite F → Integrable (Energy F) μ := by
    intro F hF
    exact (hNative.2.1 F hF).1
  exact ⟨hSigned,hFinite⟩

/-- For an explicit finite coefficient dictionary: analytic conclusion under the
  original MemLp, without any dependent chart instance search. -/
private theorem b2816_euclidean_index_fixed_public_integrable_square
    {M I : Type*} [MeasurableSpace M] (μ : Measure M) (ft : Fintype I)
    (f : M → EuclideanSpace ℝ I) :
    letI : Fintype I := ft
    MemLp f 2 μ → Integrable (fun p => ‖f p‖ ^ 2) μ := by
  letI : Fintype I := ft
  intro hf
  exact MemLp.integrable_norm_pow (p := 2) hf (by decide)

/-- Only `Fintype I` is a subsingleton, by ext of its univ; not the class of norms. -/
private theorem b2816_actual_two_complete_euclidean_index_dictionaries
    {I : Type*} (a b : Fintype I) (x : EuclideanSpace ℝ I) :
      (letI : Fintype I := a; ‖x‖ ^ 2) = (letI : Fintype I := b; ‖x‖ ^ 2) :=
  congrArg (fun d : Fintype I => (letI : Fintype I := d; ‖x‖ ^ 2))
    (Subsingleton.elim a b)

open Lean in
private def b2816BetaZetaOnlyOriginalReadSpine :
    Nat → Expr → Array Expr → Expr
  | 0, e, args => mkAppN e args
  | n+1, e, args =>
    match e.consumeMData with
    | .letE _ _ val body _ =>
        b2816BetaZetaOnlyOriginalReadSpine n (body.instantiate1 val) args
    | .lam _ _ body _ =>
        match args[0]? with
        | some v => b2816BetaZetaOnlyOriginalReadSpine n (body.instantiate1 v) (args.extract 1 args.size)
        | none => e
    | _ => mkAppN e args

open Lean Elab Tactic in
private def b2816OnlyExplicitActualJetFintype (e : Expr) (name : Name) (arity slot : Nat) :
    TacticM (Expr × Expr) := do
  let acc ← IO.mkRef (#[] : Array (Expr × Expr))
  let visit : BaseIO Unit := e.forEach fun d => do
    if d.isApp && d.getAppFn.isConstOf name && d.getAppNumArgs' == arity then
      let args := d.getAppArgs
      let i := args[1]!
      let f := args[slot]!
      if i.getAppFn.isConstOf ``CovariantSobolev.JetIndex &&
          !i.hasLooseBVars && !f.hasLooseBVars then
        acc.modify fun xs => if xs.contains (i,f) then xs else xs.push (i,f)
  liftM visit
  let got ← acc.get
  unless got.size == 1 do
    throwError "original coefficient norm expected one actual JetIndex/(Fintype) dictionary, found {got.size}"
  return got[0]!

open Lean Elab Tactic in
private def b2816ConstAtActualTypeUniverseLevels (name : Name) (xs : Array Expr) :
    TacticM Expr := do
  let env ← getEnv
  let some c := env.find? name | throwError "missing fixed generic Euclidean reader"
  let mut t := c.type
  let mut levels : Array (Name × Level) := #[]
  for x in xs do
    let .forallE _ (.sort (.succ (.param key))) rest _ := t.consumeMData |
      throwError "generic Euclidean reader lost its exact leading Type binder"
    let xType ← Meta.inferType x
    let .sort (.succ actual) := xType.consumeMData |
      throwError "actual coefficient or physical carrier is not a Type"
    levels := levels.push (key,actual)
    t := rest
  let mut out : Array Level := #[]
  for nm in c.levelParams do
    let some entry := levels.find? (fun row => row.1 == nm) |
      throwError "unmapped original Euclidean-reader universe"
    out := out.push entry.2
  return mkConst name out.toList

private def ExpectedOriginalPublicDirectIntegrabilityAndSignedB2816 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion;
    let M := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := S.adjoint.fiberBundle;
    letI := S.adjoint.vectorBundle;
    letI := S.adjoint.smoothBundle;
    letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
    letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
    letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
    letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
    letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
    letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
    letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
    letI : MeasurableSpace M := borel M;
    letI := Classical.propDecidable;
    let E := S.bundle;
    let g := S.metricData.metric;
    let μ := S.measure;
    let Z := Model 4;
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let T := ASDClosedGraph.TwoForm E;
    let VRead := CovariantSobolev.JetValue
      (n := 4) (r := Module.finrank ℝ ASDAdjoint.AdjointModel) 2 0;
    let read : T → M → VRead := fun F => CovariantWeakSobolev.weightedTensor
      ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1)
      (fun p => (F p).toContinuousMultilinearMap);
    let ordered := fun (F : T) (p : M) => ‖read F p‖ ^ 2;
    0 < ν → S.GeometryConditions →
    ∀ F : T, (MemLp (read F) 2 μ → Integrable (ordered F) μ) ∧
      (∀ p : M, ASDClosedGraph.selfDualPart E g F p = 0 →
        ASDClosedGraph.curvatureKappaDensity E g F p = (8 * Real.pi ^ 2)⁻¹ * ordered F p)

set_option linter.style.haveILetI false in
private theorem original_public_direct_integrability_and_same_signed_read :
    ExpectedOriginalPublicDirectIntegrabilityAndSignedB2816.{u} := by
  classical
  intro K disk ν omega S G M
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro E g μ Z d T VRead read ordered hν hGeom F
  constructor
  · intro hF
    run_tac
      Lean.Elab.Tactic.withMainContext do
        let ctx ← Lean.getLCtx
        let some hf := ctx.findFromUserName? `hF | throwError "original hF not found"
        let some od := ctx.findFromUserName? `ordered | throwError "original ordered read not found"
        let some F0 := ctx.findFromUserName? `F | throwError "original F not found"
        let some energy := od.value? | throwError "expected original ordered read let-operator"
        let m := hf.type.consumeMData
        unless m.getAppFn.isConstOf ``MeasureTheory.MemLp && m.getAppNumArgs' == 8 do
          throwError "original hF was not the measured Len 8 MemLp read"
        let md := m.getAppArgs
        let (i,ft) ← b2816OnlyExplicitActualJetFintype md[3]!
          ``PiLp.seminormedAddCommGroup 6 4
        let (i',ft') ← b2816OnlyExplicitActualJetFintype
          (b2816BetaZetaOnlyOriginalReadSpine 5 energy #[Lean.mkFVar F0.fvarId])
          ``PiLp.instNorm 5 3
        unless i == i' && ft == ft' do
          throwError "actual original public MemLp and its ordered norm differ on their exact finite coefficient dictionary"
        let lem ← b2816ConstAtActualTypeUniverseLevels ``b2816_euclidean_index_fixed_public_integrable_square #[md[0]!,i]
        let g ← Lean.Elab.Tactic.getMainGoal
        g.assign (Lean.mkAppN lem #[md[0]!, i, md[2]!, md[7]!, ft, md[5]!, Lean.mkFVar hf.fvarId])
        Lean.Elab.Tactic.replaceMainGoal []
        Lean.logInfo "B2816_R21E_SAME_MEMLP_PUBLIC_NORM_EXACT_DICTIONARY_7_ARGUMENTS"
  · intro p hp
    let nativeEnergy (p : M) : ℝ :=
      letI : DecidableEq (Fin 2) := instDecidableEqFin 2
      ‖read F p‖ ^ 2
    have hActualNative := b2816ActualOriginalFiniteAndPointwiseSignedRows S hν hGeom
    have hk : ASDClosedGraph.curvatureKappaDensity E g F p =
        nativeEnergy p / (8 * Real.pi ^ 2) := hActualNative.1 F p hp
    have hSame : ordered F p = nativeEnergy p := by
      run_tac
        Lean.Elab.Tactic.withMainContext do
          let ctx ← Lean.getLCtx
          let some a := ctx.findFromUserName? `ordered | throwError "no public ordered"
          let some b := ctx.findFromUserName? `nativeEnergy | throwError "no native signed norm"
          let some f := ctx.findFromUserName? `read | throwError "no same original weighted tensor"
          let some F0 := ctx.findFromUserName? `F | throwError "no same original curvature"
          let some p0 := ctx.findFromUserName? `p | throwError "no same original physical point"
          let some av := a.value? | throwError "public ordered must be a native let"
          let some bv := b.value? | throwError "native ordered must be a native let"
          let Fv := Lean.mkFVar F0.fvarId
          let pv := Lean.mkFVar p0.fvarId
          let (i,aFt) ← b2816OnlyExplicitActualJetFintype
            (b2816BetaZetaOnlyOriginalReadSpine 8 av #[Fv,pv]) ``PiLp.instNorm 5 3
          let (j,bFt) ← b2816OnlyExplicitActualJetFintype
            (b2816BetaZetaOnlyOriginalReadSpine 8 bv #[pv]) ``PiLp.instNorm 5 3
          unless i == j do throwError "native ordered and signed norm use different JetIndex types"
          let lem ← b2816ConstAtActualTypeUniverseLevels ``b2816_actual_two_complete_euclidean_index_dictionaries #[i]
          let g ← Lean.Elab.Tactic.getMainGoal
          let readAt := Lean.mkApp2 (Lean.mkFVar f.fvarId) Fv pv
          g.assign (Lean.mkAppN lem #[i,aFt,bFt,readAt])
          Lean.Elab.Tactic.replaceMainGoal []
          Lean.logInfo "B2816_R21E_SAME_ACTUAL_NATIVE_VALUE_TWO_FINITE_DICTIONARIES_4_ARGUMENTS"
    exact hk.trans <| (div_eq_inv_mul _ _).trans <|
      congrArg (fun e : ℝ => (8 * Real.pi ^ 2)⁻¹ * e) hSame.symm

#print axioms original_public_direct_integrability_and_same_signed_read

/-- Scalar cancellation for the same physical window.  The original (8π²)
AGY100 normalization uses the ordered tensor read, and the chart half-row
contributes the single factor two. This lemma does not assume a geometric
coincidence or divide an already-normalized physical measure again. -/
private theorem b2816_actual_ordered_and_half_signed_scalar
    (ν mass : ℝ) :
    ν⁻¹ * mass = (4 * Real.pi ^ 2) * ((8 * Real.pi ^ 2)⁻¹ * ((2 / ν) * mass)) := by
  have hConst : (4 * Real.pi ^ 2) * ((8 * Real.pi ^ 2)⁻¹ * 2) = (1 : ℝ) := by
    field_simp [Real.pi_ne_zero] <;> ring
  calc
    _ = 1 * (ν⁻¹ * mass) := (one_mul _).symm
    _ = ((4 * Real.pi ^ 2) * ((8 * Real.pi ^ 2)⁻¹ * 2)) * (ν⁻¹ * mass) :=
      congrArg (fun c : ℝ => c * (ν⁻¹ * mass)) hConst.symm
    _ = _ := by simp only [div_eq_mul_inv, mul_assoc]

/-- Genuine generic Bochner continuation for the ordered raw window equality.
Native B2816 will pass the original actual (q, μ, F, Y, ν, √det Γ) and the
same native signed read. This abstraction derives the identities, rather than
receiving either the desired ordered or signed integral as a hypothesis. -/
private theorem complete_ordered_actual_measure_and_signed_same_window
    {X M : Type*} [MeasurableSpace X] [MeasurableSpace M]
    (base : Measure X) (μ : Measure M) (q : X → M) (Ω Y : Set M)
    (hdomain : MeasurableSet Y) (hM : Y ⊆ Ω)
    (ν : ℝ) (hν : 0 ≤ ν)
    (ρ d half : X → ℝ) (energy κ : M → ℝ)
    (hρ : ∀ z, 0 ≤ ρ z) (hd : Measurable d) (hScale : ∀ z, d z = ν⁻¹ * ρ z)
    (hEnergy : Integrable energy μ) (isASD : Prop) :
    let src := base.withDensity (fun z => ENNReal.ofReal (d z))
    AEMeasurable q src → Measure.map q src = μ.restrict Ω →
    (∀ᵐ z ∂src, energy (q z) = 2 * half z) →
    (isASD → κ =ᵐ[μ.restrict Y] fun p => (8 * Real.pi ^ 2)⁻¹ * energy p) →
    let mass := ∫ z, (q ⁻¹' Y).indicator (fun z => ρ z * half z) z ∂base
    Integrable ((q ⁻¹' Y).indicator half) src ∧
      (∫ p in Y, energy p ∂μ) = (2 / ν) * mass ∧
      (isASD → IntegrableOn κ Y μ ∧
        ν⁻¹ * mass = 4 * Real.pi ^ 2 * (∫ p in Y, κ p ∂μ)) := by
  intro src hq hpush hPoint hSigned mass
  obtain ⟨hHalf,hPull⟩ :=
    pullback_ordered_integral_of_actual_chart_map μ src q Ω Y hdomain hM
      energy half hEnergy hq hpush hPoint
  have hRaw : (∫ z, (q ⁻¹' Y).indicator half z ∂src) = ν⁻¹ * mass :=
    remove_actual_degree_density_from_half_integral base (q ⁻¹' Y)
      half ρ d ν⁻¹ (inv_nonneg.mpr hν) hρ hd hScale
  have hActualOrdered : (∫ p in Y, energy p ∂μ) = (2 / ν) * mass := by
    rw [hPull,hRaw,div_eq_mul_inv,mul_assoc]
  refine ⟨hHalf,hActualOrdered,?_⟩
  intro hASD
  have hK := hSigned hASD
  have hk : IntegrableOn κ Y μ :=
    (hEnergy.integrableOn.const_mul ((8 * Real.pi ^ 2)⁻¹)).congr hK.symm
  have hkInt : (∫ p in Y, κ p ∂μ) =
      (8 * Real.pi ^ 2)⁻¹ * (∫ p in Y, energy p ∂μ) := by
    rw [integral_congr_ae hK, integral_const_mul]
  refine ⟨hk,?_⟩
  rw [hkInt,hActualOrdered]
  exact b2816_actual_ordered_and_half_signed_scalar ν mass


set_option linter.style.haveILetI false in
theorem the_same_original_axis_window_has_its_ordered_gram_curvature_mass :
    ExpectedWholeB2816.{u} := by
  classical
  intro K disk ν omega S G M
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : M, NormedAddCommGroup (S.bundle.Fiber q) :=
    FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : M, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : M, NormedSpace ℝ (S.bundle.Fiber q) :=
    FramedSU2Bundle.realNormedFiber S.bundle
  letI : ∀ q : M, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    FramedSU2Bundle.scalarTower S.bundle
  letI : ∀ q : M, FiniteDimensional ℂ (S.bundle.Fiber q) := ASDAdjoint.fiberFiniteDimensional S.bundle
  letI : ∀ q : M, CompleteSpace (S.bundle.Fiber q) := ASDAdjoint.fiberCompleteSpace S.bundle
  letI : ∀ q : M, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : M, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  intro E g μ Z d T VRead read ordered hν hGeom s R r C U U₀ c coord D D₀ Φ b α Γ d₀
    hR hRπ hClosed hr hSmall
  have hAxis := actual_axis_window_keeps_its_native_same_q_measure_data S hν hGeom s R r hR hRπ hClosed hr hSmall
  let q₀ := hAxis.choose
  have hAxisEvidence := hAxis.choose_spec
  have hCoreWindow := hAxisEvidence.2.2.2
  refine ⟨q₀,hAxisEvidence.1,hAxisEvidence.2.1,hAxisEvidence.2.2.1,?_⟩
  intro q Fcov chartHalf
  let ρCover : Z → ℝ := fun z =>
    Real.sqrt (b2816MatrixDetUsing b2816ClassicalFinDecision (Γ z))
  have hDensity (z : Z) : d₀ z = (ν : ℝ)⁻¹ * ρCover z :=
    b2816DensityOriginalClassicalEqNative ν b α (coord z)
  have hPoint : ∀ (F : T) (z : Z), z ∈ D₀ → ordered F (q z) = 2 * chartHalf F z :=
    b2816ActualCenteredNativePointwise S hGeom s q₀
  refine ⟨hDensity,hPoint,?_⟩
  · intro t ht htmax Bt Ω phys
    have hActualAtT : IsOpen Ω ∧ Measure.map q phys = μ.restrict Ω ∧
        AEMeasurable q phys ∧ (∀ᵐ z ∂phys, z ∈ D₀ ∧ z ∈ Bt) :=
      hCoreWindow.2 t ht htmax
    have hPush := hActualAtT.2.1
    refine ⟨hActualAtT.1,hPush,?_⟩
    have hqMeas := hActualAtT.2.2.1
    have hOff := hActualAtT.2.2.2
    have hdMeas : Measurable d₀ :=
      (original_cone_volume_density_contDiff ν b).continuous.measurable.comp
        (show Continuous coord by fun_prop).measurable
    intro F hF Y hY hSubY coveringDensity mass
    let κ := ASDClosedGraph.curvatureKappaDensity E g F
    have hAnalytic := original_public_direct_integrability_and_same_signed_read S hν hGeom F
    have hEnergy : Integrable (ordered F) μ := hAnalytic.1 hF
    have hPointAE : ∀ᵐ z ∂phys, ordered F (q z) = 2 * chartHalf F z :=
      hOff.mono fun z hz => hPoint F z hz.1
    have hSigned (hASD : ∀ᵐ p ∂μ.restrict Y, ASDClosedGraph.selfDualPart E g F p = 0) :
        κ =ᵐ[μ.restrict Y] fun p => (8 * Real.pi ^ 2)⁻¹ * ordered F p := by
      filter_upwards [hASD] with p hp
      exact hAnalytic.2 p hp
    exact complete_ordered_actual_measure_and_signed_same_window
      ((volume : Measure Z).restrict Bt) μ q Ω Y hY hSubY (ν : ℝ) (Nat.cast_nonneg _)
      ρCover d₀ (chartHalf F) (ordered F) κ (fun _ => Real.sqrt_nonneg _)
      hdMeas hDensity hEnergy (∀ᵐ p ∂μ.restrict Y, ASDClosedGraph.selfDualPart E g F p = 0)
      hqMeas hPush hPointAE hSigned


open Lean in
run_cmd do
  let env ← getEnv
  let root := `KnotHolonomy.ProofExecution20261113.OriginalSameRawAxisWindowOrderedCurvatureHasItsExactGramEnergy.the_same_original_axis_window_has_its_ordered_gram_curvature_mass
  let roles : Array (Name × Name × String) := #[
    (`KnotHolonomy.ProofExecution20261113.OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures.the_same_original_ordinary_and_axis_windows_have_their_nested_physical_measures,
      `KnotHolonomy.ProofExecution20261113.OriginalASDNestedChartWindowsHaveTheirActualPhysicalMeasures, "AGY94_actual_axis_window_measure"),
    (`KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity.the_same_original_normal_cover_metric_extends_with_its_positive_physical_density,
      `KnotHolonomy.ProofExecution20261113.OriginalASDNormalCoverHasItsActualSmoothMetricDensity, "B1604_actual_original_cover_Gram"),
    (`KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa.the_same_original_weak_curvature_has_its_native_finite_energy_and_kappa,
      `KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa, "AGY100_finite_native_energy_and_signed_window"),
    (``density_eq_scaled_gram, `KnotHolonomy.ProofExecution20261113.OriginalASDNativeWeakGaugesHaveTheirActualNormalizedCoverCores,
      "B1610_exact_actual_degree_normalized_density"),
    (``bilinear_slots, `KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms,
      "B1631PhysicalHodge_real_two_slot_linear_evaluation"),
    (``unweighted_tensor_readout, `KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness,
      "B1627_original_unit_weight_native_tensor"),
    (`KnotHolonomy.ProofExecution20261113.CFCMetricReadout.originalTensorReadout_norm_sq, `KnotHolonomy.ProofExecution20261113.CFCMetricReadout,
      "original_CFC_native_ordered_tensor_norm")]
  let seen ← IO.mkRef (#[root] : Array Name)
  let pending ← IO.mkRef (#[root] : Array Name)
  let records ← IO.mkRef (#[] : Array (Name × Name × Nat))
  for _ in [:4096] do
    let now ← pending.get
    if now.isEmpty then break
    let curr := now.back!
    pending.set now.pop
    let some ci := env.find? curr | throwError "missing actual B2816 reachable source declaration"
    let some body := ci.value? (allowOpaque := true) | continue
    let visit : BaseIO Unit := body.forEach fun exp => do
      if let .const n _ := exp then
        if (env.getModuleIdxFor? n).isNone then
          let visited ← seen.get
          unless visited.contains n do
            seen.modify (·.push n)
            pending.modify (·.push n)
      if exp.isApp then
        if let .const n _ := exp.getAppFn then
          if roles.any (fun role => role.1 == n) then
            records.modify (·.push (n,curr,exp.getAppNumArgs'))
    liftM visit
  unless (← pending.get).isEmpty do throwError "B2816 bounded rooted walk exceeded its source declaration budget"
  for (head,home,label) in roles do
    let origin := (env.getModuleIdxFor? head).map (fun k => env.header.moduleNames[k]!)
    unless origin == some home do throwError "B2816 actual immutable supplier origin differs: {label}"
    let xs := (← records.get).filter fun r => r.1 == head
    let maxAr := xs.foldl (fun m r => max m r.2.2) (0 : Nat)
    unless maxAr > 0 do throwError "B2816 missing original rooted role: {label}"
    let sites := (xs.filter (fun r => r.2.2 == maxAr)).map fun r => r.2.1
    logInfo m!"B2816_ACTUAL_ROOTED_NATIVE_APPLICATION {label} {head} origin={origin} argc={maxAr} rootedCallers={sites.toList}"
  let tangent := ``same_original_normal_cover_tangent_equiv
  let tangentOrigin := (env.getModuleIdxFor? tangent).map (fun k => env.header.moduleNames[k]!)
  unless tangentOrigin.isSome do throwError "B2816 tangent equivalence is not imported"
  let values ← seen.get
  let mut hits : Array (Name × Nat) := #[]
  for d in values do
    let some ci := env.find? d | continue
    let some value := ci.value? (allowOpaque := true) | continue
    let maxRef ← IO.mkRef (0 : Nat)
    let check : BaseIO Unit := value.forEach fun e =>
      if e.isApp && e.getAppFn.isConstOf tangent then maxRef.modify (max e.getAppNumArgs') else pure ()
    liftM check
    let k ← maxRef.get
    if k > 0 then hits := hits.push (d,k)
  unless !hits.isEmpty do throwError "B2816 missing actual cover tangent equivalence application"
  logInfo m!"B2816_ACTUAL_ROOTED_COVER_TANGENT {tangent} origin={tangentOrigin} containingNativeCalls={hits.toList}"
  let aa ← collectAxioms root
  unless aa.all (fun a => a == ``Classical.choice || a == ``Quot.sound || a == ``propext) do
    throwError "B2816 original raw proof has a nonstandard recursive axiom"

#print axioms the_same_original_axis_window_has_its_ordered_gram_curvature_mass

end KnotHolonomy.ProofExecution20261113.OriginalSameRawAxisWindowOrderedCurvatureHasItsExactGramEnergy
