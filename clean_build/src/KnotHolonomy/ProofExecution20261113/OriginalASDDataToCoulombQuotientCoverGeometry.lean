import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.EndGaugeClosureSequences
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedScalarGaugeQuotient
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactAnchorScalarCoulomb
import KnotHolonomy.ProofExecution20261113.OriginalASDParametrixGlobalGluing
import KnotHolonomy.ProofExecution20261113.OriginalASDHigherFredholmPhysicalCokernel
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHigherGraphAndPhysicalDecay
import KnotHolonomy.ProofExecution20261113.OriginalSobolevGaugeActionAndOrbit
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Topology.Constructions
import KnotHolonomy.ProofExecution20261113.AdjointZeroJetFaithfulness
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation

noncomputable section
open Set Filter Function MeasureTheory Bundle Manifold Module _root_.Topology KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold MeasureTheory BigOperators InnerProductSpace ENNReal Matrix Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

universe u v

section OriginalReferenceScalarPrincipalTrace

set_option maxHeartbeats 600000 in
/-- Construct the bounded ambient L2 metric-frame second-jet trace on the
actual original scalar H2 carrier, with its exact same-core differential values.
This is the reference top-order part, before physical weight/connection terms. -/
theorem original_scalar_reference_principal_trace :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ)
      (φ : ASDGeometry.Complement G → ℝ),
      (∀ p, φ p ≠ 0) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev E J atlas g μ Aref Dref 0 2)
      (read : X → ASDAdjoint.CovariantTensor E 0),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ Aref Dref 0 2 φ (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ N : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0) 2 μ,
      (∀ x, N x = (scalarSecondJetTrace ASDDomains.coefficientDimension).compLpL 2 μ
        ((enc x).val ⟨2,by decide⟩)) ∧
      (∀ a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref 0 2,
        (fun p => N (enc.symm (ASDDomains.ofCore E J atlas g μ Aref Dref 0 2 a)) p) =ᵐ[μ]
          fun p => scalarSecondJetTrace ASDDomains.coefficientDimension
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
              ASDDomains.coefficientBasis (fun _ => 1) a.val.val 2 p)) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref hμ φ hφ X _ _ enc read hPhys hlin
  obtain ⟨F,hFi,hFval,hFrange,hFclosed⟩ := original_carrier_full_jet_clm E J atlas g μ Aref Dref
    hμ 0 2 φ hφ X enc read hPhys hlin
  let j : Fin (2+1) := ⟨2,by decide⟩
  let tr := scalarSecondJetTrace ASDDomains.coefficientDimension
  let N := (tr.compLpL 2 μ).comp (originalJetComponent μ F j)
  refine ⟨N,?_,?_⟩
  · intro x
    change tr.compLpL 2 μ (originalJetComponent μ F j x) = _
    rw [originalJetComponent_value,hFval]
  · intro a
    have hjet : originalJetComponent μ F j
        (enc.symm (ASDDomains.ofCore E J atlas g μ Aref Dref 0 2 a)) =
        (a.val.property.2 j).toLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
          g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val 2) := by
      rw [originalJetComponent_value,hFval,enc.apply_symm_apply]
      rfl
    change (fun p => tr.compLpL 2 μ
      (originalJetComponent μ F j (enc.symm (ASDDomains.ofCore E J atlas g μ Aref Dref 0 2 a))) p) =ᵐ[μ] _
    rw [hjet]
    filter_upwards [tr.coeFn_compLpL ((a.val.property.2 j).toLp _),
      (a.val.property.2 j).coeFn_toLp] with p hp hpa
    exact hp.trans (congrArg tr hpa)

#print axioms original_scalar_reference_principal_trace
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_SCALAR_REFERENCE_PRINCIPAL_TRACE_NOT_PASS"
end OriginalReferenceScalarPrincipalTrace

section BilinearMetricTrace
variable {E : Type u} [AddCommGroup E] [Module ℝ E]
  {W : Type v} [AddCommGroup W] [Module ℝ W]

set_option maxHeartbeats 300000 in
theorem bilinear_diagonal_frame_change {n : ℕ}
    (T : MultilinearMap ℝ (fun _ : Fin 2 => E) W)
    (e : Fin n → E) (R : Matrix (Fin n) (Fin n) ℝ) :
    (∑ a : Fin n, T ![∑ j : Fin n, R j a • e j, ∑ j : Fin n, R j a • e j]) =
      ∑ j : Fin n, ∑ k : Fin n, (R * R.transpose) j k • T ![e j,e k] := by
  classical
  have hd (a : Fin n) :
      T ![∑ j : Fin n, R j a • e j, ∑ j : Fin n, R j a • e j] =
        ∑ j : Fin n, ∑ k : Fin n, (R j a * R k a) • T ![e j,e k] := by
    have he : ![∑ j : Fin n, R j a • e j, ∑ j : Fin n, R j a • e j] =
        (fun _ : Fin 2 => ∑ j : Fin n, R j a • e j) := by
      ext i
      fin_cases i <;> rfl
    rw [he,T.map_sum]
    simp_rw [T.map_smul_univ]
    simp only [Fin.prod_univ_two]
    calc
      _ = ∑ jk : Fin n × Fin n, (R jk.1 a * R jk.2 a) • T ![e jk.1,e jk.2] := by
        apply Fintype.sum_equiv (finTwoArrowEquiv (Fin n))
        intro v
        have hv : (fun i : Fin 2 => e (v i)) = ![e (v 0),e (v 1)] := by
          ext i
          fin_cases i <;> rfl
        change (R (v 0) a * R (v 1) a) • T (fun i => e (v i)) =
          (R (v 0) a * R (v 1) a) • T ![e (v 0),e (v 1)]
        rw [hv]
      _ = _ := Fintype.sum_prod_type _
  simp_rw [hd]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_smul]
  simp only [Matrix.mul_apply,Matrix.transpose_apply]

#print axioms bilinear_diagonal_frame_change
end BilinearMetricTrace

section ActualMetricFrameTrace
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {W : Type v} [AddCommGroup W] [Module ℝ W]

set_option maxHeartbeats 300000 in
/-- The metric-frame trace is exactly the inverse original metric-Gram
contraction, for the same actual covariant bilinear tensor. -/
theorem actual_metric_frame_trace (g : SmoothMetric (n := n) M) (q : M)
    (T : MultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 n) q) W) :
    (∑ i : Fin n, T ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]) =
      ∑ j : Fin n, ∑ k : Fin n, (CovariantSobolev.metricGram g q)⁻¹ j k •
        T ![CovariantSobolev.tangentFrame q j,CovariantSobolev.tangentFrame q k] := by
  classical
  let A := CovariantSobolev.metricGram g q
  let S := CFC.sqrt A
  let R := S⁻¹
  have hS : S.transpose = S := by
    have hh := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  have hSq : S*S = A := CFC.sqrt_mul_sqrt_self A
    (CFCMetricReadout.metricGram_posDef g q).posSemidef.nonneg
  have hR : R*R.transpose = A⁻¹ := by
    dsimp only [R]
    rw [Matrix.transpose_nonsing_inv,hS,← Matrix.mul_inv_rev,hSq]
  have hh := bilinear_diagonal_frame_change T (CovariantSobolev.tangentFrame q) R
  rw [hR] at hh
  simpa only [R,S,A,CovariantSobolev.metricFrame] using hh

#print axioms actual_metric_frame_trace
run_cmd Lean.logInfo "AGY30:ACTUAL_METRIC_FRAME_INVERSE_GRAM_TRACE_NOT_PASS"
end ActualMetricFrameTrace

section ActualScalarCovariantJetTrace

set_option maxHeartbeats 600000 in
/-- The original native scalar covariant second jet has the same metric trace
in the orthonormal metric frame and in the contract's tangent/Gram formula. -/
theorem original_scalar_second_jet_trace :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (c : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel c →
    ∀ p : ASDGeometry.Complement G,
      (∑ i : Fin 4, CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 p
        ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i]) =
      ∑ j : Fin 4, ∑ k : Fin 4, (CovariantSobolev.metricGram g p)⁻¹ j k •
        CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 p
          ![CovariantSobolev.tangentFrame p j,CovariantSobolev.tangentFrame p k] := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D c hc p
  let T := AdjointHigherCovariantJets.smoothJetTensor E J g A D c hc 2 p
  have hv (v : Fin 2 → TangentSpace (𝓡 4) p) :
      T v = CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 p v :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D c hc 2 p) v
  calc
    _ = ∑ i : Fin 4, T ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i] := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hv _).symm
    _ = ∑ j : Fin 4, ∑ k : Fin 4, (CovariantSobolev.metricGram g p)⁻¹ j k •
        T ![CovariantSobolev.tangentFrame p j,CovariantSobolev.tangentFrame p k] :=
      actual_metric_frame_trace g p T.toMultilinearMap
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [hv]

#print axioms original_scalar_second_jet_trace
run_cmd Lean.logInfo "AGY30:ORIGINAL_NATIVE_SCALAR_JET_TRACE_NOT_PASS"
end ActualScalarCovariantJetTrace

section OriginalScalarNativeDeltaCore

/-- The literal scalar core formula from the fixed contract, as an actual
zero-form on the same bundle. No closed-domain or inverse claim is included. -/
def scalarNativeDeltaCore :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (c : ASDAdjoint.CovariantTensor E 0), ASDAdjoint.CovariantTensor E 0 := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D c
  exact fun p => ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => TangentSpace (𝓡 4) p)
    (-(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g p)⁻¹ i j •
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 p
        ![CovariantSobolev.tangentFrame p i,CovariantSobolev.tangentFrame p j]))

set_option maxHeartbeats 600000 in
/-- The constructed metric-frame trace reads the exact physical scalar core
formula, with the original CFC metric coefficient and native connection. -/
theorem original_scalar_delta_core_trace_readout :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (c : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel c →
    ∀ p : ASDGeometry.Complement G,
      scalarSecondJetTrace ASDDomains.coefficientDimension
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
          ASDDomains.coefficientBasis (fun _ => 1) c 2 p) =
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) (scalarNativeDeltaCore E J g A D c) p := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D c hc p
  let v := fun i : Fin 4 => CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 p
    ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i]
  let C := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber E)
    ASDAdjoint.AdjointModel p ASDDomains.coefficientBasis
  have hd : scalarNativeDeltaCore E J g A D c p 0 = -(∑ i : Fin 4, v i) := by
    change -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g p)⁻¹ i j •
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 p
        ![CovariantSobolev.tangentFrame p i,CovariantSobolev.tangentFrame p j]) = _
    exact (congrArg Neg.neg (original_scalar_second_jet_trace E J g A D c hc p)).symm
  have he (i : Fin 4) :
      (fun j : Fin 2 => CovariantSobolev.metricFrame g p (![i,i] j)) =
        ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i] := by
    ext j
    fin_cases j <;> rfl
  apply PiLp.ext
  intro a
  rw [scalarSecondJetTrace_value]
  simp only [CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,PiLp.toLp_apply,one_mul]
  have he0 : (fun j : Fin 0 => CovariantSobolev.metricFrame g p (a.1 j)) = 0 :=
    Subsingleton.elim _ _
  rw [he0]
  change -(∑ i : Fin 4, CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis p
      (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 p
        (fun j => CovariantSobolev.metricFrame g p (![i,i] j))) a.2) =
    CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis p
      (scalarNativeDeltaCore E J g A D c p 0) a.2
  have hs : (∑ i : Fin 4, CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis p
        (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 p
          (fun j => CovariantSobolev.metricFrame g p (![i,i] j))) a.2) =
      ∑ i : Fin 4, CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
        ASDDomains.coefficientBasis p (v i) a.2 := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z : ASDAdjoint.Fiber E p => CovariantSobolev.metricFiberCoefficient
      ASDAdjoint.AdjointModel ASDDomains.coefficientBasis p z a.2)
      (congrArg (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 p) (he i))
  rw [hs,hd]
  have hC (z : ASDAdjoint.Fiber E p) : C z a.2 =
      CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis p z a.2 := by
    have hh := congrArg (fun z : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) => z a.2)
      (congrFun (CFCMetricReadout.originalFiberIsometry_full_value (n := 4)
        (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel p ASDDomains.coefficientBasis) z)
    simpa only [PiLp.toLp_apply] using hh
  have hsum : C (-(∑ i : Fin 4, v i)) a.2 = -(∑ i : Fin 4, C (v i) a.2) := by
    rw [map_neg,map_sum]
    change -((∑ i : Fin 4, C (v i)) a.2) = -(∑ i : Fin 4, C (v i) a.2)
    exact congrArg Neg.neg (map_sum (PiLp.proj (𝕜 := ℝ) 2
      (fun _ : Fin ASDDomains.coefficientDimension => ℝ) a.2)
        (fun i : Fin 4 => C (v i)) Finset.univ)
  calc
    _ = -(∑ i : Fin 4, C (v i) a.2) := by simp only [hC]
    _ = C (-(∑ i : Fin 4, v i)) a.2 := hsum.symm
    _ = _ := hC _

#print axioms original_scalar_delta_core_trace_readout
run_cmd Lean.logInfo "AGY30:ORIGINAL_LITERAL_SCALAR_DELTA_CORE_READOUT_NOT_PASS"
end OriginalScalarNativeDeltaCore

section OriginalReferenceScalarDeltaExtension

set_option maxHeartbeats 600000 in
/-- The exact original reference scalar core has a bounded extension from
its actual H2 carrier into ambient coefficient L2, with the literal native
metric-Gram Laplacian formula and finite output norm on every original core. -/
theorem original_reference_scalar_delta_bounded_extension :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ)
      (φ : ASDGeometry.Complement G → ℝ),
      (∀ p, φ p ≠ 0) →
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev E J atlas g μ Aref Dref 0 2)
      (read : X → ASDAdjoint.CovariantTensor E 0),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ Aref Dref 0 2 φ (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ N : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 0) 2 μ,
      (∀ x, N x = (scalarSecondJetTrace ASDDomains.coefficientDimension).compLpL 2 μ
        ((enc x).val ⟨2,by decide⟩)) ∧
      (∀ a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref 0 2,
        let out := CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
          ASDDomains.coefficientBasis (fun _ => 1) (scalarNativeDeltaCore E J g Aref Dref a.val.val);
        (fun p => N (enc.symm (ASDDomains.ofCore E J atlas g μ Aref Dref 0 2 a)) p) =ᵐ[μ] out ∧
          MemLp out 2 μ) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref hμ φ hφ X _ _ enc read hPhys hlin
  obtain ⟨N,hcoord,hcore⟩ := original_scalar_reference_principal_trace E J atlas g μ Aref Dref
    hμ φ hφ X enc read hPhys hlin
  refine ⟨N,hcoord,?_⟩
  intro a
  have hread : (fun p => N (enc.symm (ASDDomains.ofCore E J atlas g μ Aref Dref 0 2 a)) p) =ᵐ[μ]
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) (scalarNativeDeltaCore E J g Aref Dref a.val.val) := by
    filter_upwards [hcore a] with p hp
    exact hp.trans (original_scalar_delta_core_trace_readout E J g Aref Dref a.val.val a.val.property.1 p)
  exact ⟨hread,(memLp_congr_ae hread).mp
    (Lp.memLp (N (enc.symm (ASDDomains.ofCore E J atlas g μ Aref Dref 0 2 a))))⟩

#print axioms original_reference_scalar_delta_bounded_extension
run_cmd Lean.logInfo "AGY30:ORIGINAL_REFERENCE_SCALAR_NATIVE_DELTA_BOUNDED_NOT_PASS"
end OriginalReferenceScalarDeltaExtension

section OriginalCoreCarrierDensity

theorem original_core_dense_in_carrier :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (degree k : ℕ) (X : Type v) [TopologicalSpace X]
      (enc : X ≃ₜ ASDDomains.Sobolev E J atlas g μ Aref Dref degree k),
      DenseRange (fun a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref degree k =>
        enc.symm (ASDDomains.ofCore E J atlas g μ Aref Dref degree k a)) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k X _ enc
  have hd : DenseRange (ASDDomains.ofCore E J atlas g μ Aref Dref degree k) := by
    intro x
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    change x.val ∈ closure (Subtype.val '' Set.range (ASDDomains.ofCore E J atlas g μ Aref Dref degree k))
    rw [← Set.range_comp]
    exact x.property
  exact enc.symm.surjective.denseRange.comp hd enc.symm.continuous

#print axioms original_core_dense_in_carrier
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_CORE_CARRIER_DENSITY_NOT_PASS"
end OriginalCoreCarrierDensity

section PositiveFullAxisWeight

set_option maxHeartbeats 300000 in
/-- The inverse uses exactly the positive full-cover lift supplied by the input. -/
theorem same_full_positive_lift_supplies_the_same_inverse_weight
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
    (∀ s : Completion.Surface disk, ∃ f : Model 4 → ℝ,
      ContDiffOn ℝ ∞ f
        (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < f z)) →
    ASDDomains.OrbifoldScalar S.bundle S.atlas (fun q => (S.weight q)⁻¹) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro h s
  obtain ⟨f, hf, hval, hdeck, hpos⟩ := h s
  refine ⟨fun z => (f z)⁻¹, hf.inv (fun z hz => (hpos z hz).ne'), ?_, ?_⟩
  · intro z
    exact congrArg Inv.inv (hval z)
  · intro k z hz
    exact congrArg Inv.inv (hdeck k z hz)

set_option maxHeartbeats 300000 in
/-- Each finite jet of a positive smooth function, its inverse and its logarithm
has a common bound on the same compact subset of the original open source. -/
theorem positive_weight_compact_jet_bounds
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U K : Set E} {f : E → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hp : ∀ z ∈ U, 0 < f z) (hK : IsCompact K) (hKU : K ⊆ U)
    (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j f z‖ ≤ C ∧
      ‖iteratedFDeriv ℝ j (fun z => (f z)⁻¹) z‖ ≤ C ∧
      ‖iteratedFDeriv ℝ j (fun z => Real.log (f z)) z‖ ≤ C := by
  have hi : ContDiffOn ℝ ∞ (fun z => (f z)⁻¹) U :=
    hf.inv (fun z hz => (hp z hz).ne')
  have hl : ContDiffOn ℝ ∞ (fun z => Real.log (f z)) U :=
    hf.log (fun z hz => (hp z hz).ne')
  have hc := ContinuousOn.continuousOn_iteratedFDeriv hf hU (k := j) (by simp)
  have hci := ContinuousOn.continuousOn_iteratedFDeriv hi hU (k := j) (by simp)
  have hcl := ContinuousOn.continuousOn_iteratedFDeriv hl hU (k := j) (by simp)
  obtain ⟨b, hb⟩ := hK.bddAbove_image (hc.norm.mono hKU)
  obtain ⟨bi, hbi⟩ := hK.bddAbove_image (hci.norm.mono hKU)
  obtain ⟨bl, hbl⟩ := hK.bddAbove_image (hcl.norm.mono hKU)
  refine ⟨max b 0 + max bi 0 + max bl 0 + 1, by positivity, ?_⟩
  intro z hz
  have h1 := hb ⟨z,hz,rfl⟩
  have h2 := hbi ⟨z,hz,rfl⟩
  have h3 := hbl ⟨z,hz,rfl⟩
  have hbb := le_max_left b 0
  have hbib := le_max_left bi 0
  have hblb := le_max_left bl 0
  have hb0 := le_max_right b 0
  have hbi0 := le_max_right bi 0
  have hbl0 := le_max_right bl 0
  exact ⟨by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 300000 in
/-- A single constant controls all jets through the prescribed finite order. -/
theorem positive_weight_compact_all_jet_bounds
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U K : Set E} {f : E → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hp : ∀ z ∈ U, 0 < f z) (hK : IsCompact K) (hKU : K ⊆ U)
    (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ k, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ j f z‖ ≤ C ∧
      ‖iteratedFDeriv ℝ j (fun z => (f z)⁻¹) z‖ ≤ C ∧
      ‖iteratedFDeriv ℝ j (fun z => Real.log (f z)) z‖ ≤ C := by
  induction k with
  | zero =>
    obtain ⟨C, hC, hb⟩ := positive_weight_compact_jet_bounds hU hf hp hK hKU 0
    refine ⟨C,hC,?_⟩
    intro j hj z hz
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    exact hb z hz
  | succ k ih =>
    obtain ⟨C, hC, hb⟩ := ih
    obtain ⟨D, hD, hd⟩ := positive_weight_compact_jet_bounds hU hf hp hK hKU (k+1)
    refine ⟨max C D, lt_of_lt_of_le hC (le_max_left _ _), ?_⟩
    intro j hj z hz
    rcases (Nat.le_succ_iff.mp hj) with hj | rfl
    · obtain ⟨h1,h2,h3⟩ := hb j hj z hz
      exact ⟨h1.trans (le_max_left _ _), h2.trans (le_max_left _ _), h3.trans (le_max_left _ _)⟩
    · obtain ⟨h1,h2,h3⟩ := hd z hz
      exact ⟨h1.trans (le_max_right _ _), h2.trans (le_max_right _ _), h3.trans (le_max_right _ _)⟩

set_option maxHeartbeats 300000 in
/-- The same actual full-axis representative provides the inverse, logarithm,
deck invariance and every finite compact-body jet estimate. -/
theorem same_original_positive_weight_body_data
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
  letI := S.completion.ambientCharts;
  letI := S.completion.ambientManifold;
    (∀ s : Completion.Surface disk, ∃ f : Model 4 → ℝ,
      ContDiffOn ℝ ∞ f
        (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (k : ℤ) (z : Model 4),
        z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
        f (ASDAdjoint.deckCoordinates ν k z) = f z) ∧
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < f z)) →
    ASDDomains.OrbifoldScalar S.bundle S.atlas (fun q => (S.weight q)⁻¹) ∧
    (∀ s : Completion.Surface disk, ∃ f : Model 4 → ℝ,
      let U := ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart;
      ContDiffOn ℝ ∞ f U ∧
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        f z.val = S.weight (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
      (∀ (a : ℤ) z, z ∈ U → f (ASDAdjoint.deckCoordinates ν a z) = f z) ∧
      (∀ z ∈ U, 0 < f z) ∧
      ContDiffOn ℝ ∞ (fun z => (f z)⁻¹) U ∧
      ContDiffOn ℝ ∞ (fun z => Real.log (f z)) U ∧
      (∀ (a : ℤ) z, z ∈ U →
        (f (ASDAdjoint.deckCoordinates ν a z))⁻¹ = (f z)⁻¹ ∧
        Real.log (f (ASDAdjoint.deckCoordinates ν a z)) = Real.log (f z)) ∧
      (∀ (C : Set (Model 4)), IsCompact C → C ⊆ U → ∀ k : ℕ,
        ∃ M : ℝ, 0 < M ∧ ∀ j ≤ k, ∀ z ∈ C,
          ‖iteratedFDeriv ℝ j f z‖ ≤ M ∧
          ‖iteratedFDeriv ℝ j (fun z => (f z)⁻¹) z‖ ≤ M ∧
          ‖iteratedFDeriv ℝ j (fun z => Real.log (f z)) z‖ ≤ M)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro h
  refine ⟨same_full_positive_lift_supplies_the_same_inverse_weight S h, ?_⟩
  intro s
  obtain ⟨f,hf,hval,hdeck,hpos⟩ := h s
  refine ⟨f,hf,hval,hdeck,hpos,hf.inv (fun z hz => (hpos z hz).ne'),
    hf.log (fun z hz => (hpos z hz).ne'),?_,?_⟩
  · intro a z hz
    rw [hdeck a z hz]
    exact ⟨rfl,rfl⟩
  · intro C hC hCU k
    exact positive_weight_compact_all_jet_bounds
      (ASDGeometry.uniformizingSource_isOpen S.completion ν (S.atlas.charts s).chart)
      hf hpos hC hCU k

#print axioms same_original_positive_weight_body_data
#print axioms same_full_positive_lift_supplies_the_same_inverse_weight
#print axioms positive_weight_compact_jet_bounds
run_cmd Lean.logInfo "AGY30:POSITIVE_FULL_AXIS_WEIGHT_COMPACT_JETS_NOT_PASS"
end PositiveFullAxisWeight

section OriginalReferenceScalarGradient

/-- The literal first-jet indices are flattened into the requested
four-times-fiber-dimension gradient coordinates. -/
def scalarFirstJetFlatten (r : ℕ) :
    CovariantSobolev.JetValue (n := 4) (r := r) 0 1 ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (4*r)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    ((Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin 4)) (Equiv.refl (Fin r))).trans
      finProdFinEquiv)

theorem scalarFirstJetFlatten_value (r : ℕ)
    (v : CovariantSobolev.JetValue (n := 4) (r := r) 0 1) (i : Fin 4) (a : Fin r) :
    scalarFirstJetFlatten r v (finProdFinEquiv (i,a)) = v ((fun _ => i),a) := by
  change v ((Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin 4)) (Equiv.refl (Fin r))).symm
    (finProdFinEquiv.symm (finProdFinEquiv (i,a)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 600000 in
/-- The reference first derivative extends from the same original orbifold
core to every prescribed scalar carrier of order at least one. The original
metric-frame coefficients and the exact requested gradient dimension are kept. -/
theorem original_reference_scalar_gradient_bounded_extension :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI := J.fiberBundle;
    letI := J.vectorBundle;
    letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ)
      (φ : ASDGeometry.Complement G → ℝ),
      (∀ p, φ p ≠ 0) →
    ∀ (k : ℕ) (hk : 1 ≤ k),
    ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev E J atlas g μ Aref Dref 0 k)
      (read : X → ASDAdjoint.CovariantTensor E 0),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ Aref Dref 0 k φ (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ d : X →L[ℝ] Lp (EuclideanSpace ℝ (Fin (4*ASDDomains.coefficientDimension))) 2 μ,
      (∀ x, d x = (scalarFirstJetFlatten ASDDomains.coefficientDimension).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μ
        ((enc x).val ⟨1,Nat.lt_succ_of_le hk⟩)) ∧
      (∀ a : ASDDomains.OrbifoldCore E J atlas g μ Aref Dref 0 k,
        (fun p => d (enc.symm (ASDDomains.ofCore E J atlas g μ Aref Dref 0 k a)) p) =ᵐ[μ]
          fun p => scalarFirstJetFlatten ASDDomains.coefficientDimension
            (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val
              ASDDomains.coefficientBasis (fun _ => 1) a.val.val 1 p)) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref hμ φ hφ k hk X _ _ enc read hPhys hlin
  obtain ⟨F,hFi,hFval,hFrange,hFclosed⟩ := original_carrier_full_jet_clm E J atlas g μ Aref Dref
    hμ 0 k φ hφ X enc read hPhys hlin
  let j : Fin (k+1) := ⟨1,Nat.lt_succ_of_le hk⟩
  let fl := (scalarFirstJetFlatten ASDDomains.coefficientDimension).toContinuousLinearEquiv.toContinuousLinearMap
  let d := (fl.compLpL 2 μ).comp (originalJetComponent μ F j)
  refine ⟨d,?_,?_⟩
  · intro x
    change fl.compLpL 2 μ (originalJetComponent μ F j x) = _
    rw [originalJetComponent_value,hFval]
  · intro a
    have hjet : originalJetComponent μ F j
        (enc.symm (ASDDomains.ofCore E J atlas g μ Aref Dref 0 k a)) =
        (a.val.property.2 j).toLp (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
          g Dref.val ASDDomains.coefficientBasis (fun _ => 1) a.val.val 1) := by
      rw [originalJetComponent_value,hFval,enc.apply_symm_apply]
      rfl
    change (fun p => fl.compLpL 2 μ
      (originalJetComponent μ F j (enc.symm (ASDDomains.ofCore E J atlas g μ Aref Dref 0 k a))) p) =ᵐ[μ] _
    rw [hjet]
    filter_upwards [fl.coeFn_compLpL ((a.val.property.2 j).toLp _),
      (a.val.property.2 j).coeFn_toLp] with p hp hpa
    exact hp.trans (congrArg fl hpa)

#print axioms scalarFirstJetFlatten
#print axioms original_reference_scalar_gradient_bounded_extension
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_REFERENCE_SCALAR_GRADIENT_NOT_PASS"
end OriginalReferenceScalarGradient

section OriginalOrbifoldWeightMultiplication

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 300000 in
/-- Multiplication uses the actual scalar lift and tensor lift in the same
chart, with the original tangent deck differential in every tensor slot. -/
theorem original_orbifold_scalar_mul_tensor
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
    (φ : ASDGeometry.Complement G → ℝ) (hφ : ASDDomains.OrbifoldScalar E atlas φ)
    (degree : ℕ) (T : ASDAdjoint.CovariantTensor E degree)
    (hT : ASDAdjoint.OrbifoldSmoothTensor E atlas degree T) :
    ASDAdjoint.OrbifoldSmoothTensor E atlas degree (fun p => φ p • T p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro s
  obtain ⟨f,hf,hfp,hfe⟩ := hφ s
  obtain ⟨g,hg,hgp,hge⟩ := hT s
  refine ⟨fun z => f z • g z,hf.smul hg,?_,?_⟩
  · intro z v
    change f z.val • g z.val v = _
    rw [hfp z,hgp z v]
    exact ((atlas.charts s).fiberIsometry z).map_smul _ _ |>.symm
  · intro a z hz v
    change f (ASDAdjoint.deckCoordinates ν a z) •
      g (ASDAdjoint.deckCoordinates ν a z)
        (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν a) z (v i)) = _
    rw [hfe a z hz,hge a z hz v]
    exact ((atlas.charts s).isotropy a).map_smul _ _ |>.symm

#print axioms original_orbifold_scalar_mul_tensor
run_cmd Lean.logInfo "AGY30:ACTUAL_SCALAR_WEIGHT_ORBIFOLD_TENSOR_PRODUCT_NOT_PASS"
end OriginalOrbifoldWeightMultiplication

section OriginalSmoothWeightMultiplication

set_option maxHeartbeats 300000 in
theorem original_smooth_scalar_mul_tensor
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (degree : ℕ) (T : ASDAdjoint.CovariantTensor E degree),
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (fun p => φ p • T p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro φ hφ degree T hT q index
  have hc : ContDiffOn ℝ ∞ (fun z => φ ((extChartAt (𝓡 4) q).symm z))
      (extChartAt (𝓡 4) q).target :=
    (hφ.comp_contMDiffOn (contMDiffOn_extChartAt_symm q)).contDiffOn
  apply ((hc.mono inter_subset_left).smul (hT q index)).congr
  intro z hz
  exact ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).linear ℝ hz.2).2 _ _

set_option maxHeartbeats 300000 in
/-- At order zero, scalar multiplication takes place before the native readout. -/
theorem original_zero_jet_variable_scalar_mul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (φ : ASDGeometry.Complement G → ℝ) (degree : ℕ)
      (T : ASDAdjoint.CovariantTensor E degree) (p : ASDGeometry.Complement G),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) (fun q => φ q • T q) 0 p =
      φ p • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) T 0 p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D φ degree T p
  apply WithLp.ofLp_injective 2
  funext index
  simp only [CovariantSobolev.weightedJet, CovariantSobolev.jetAt,
    CovariantSobolev.iteratedCovariantJet, ContinuousMultilinearMap.smul_apply,
    CovariantSobolev.metricFiberCoefficient, map_smul, Finsupp.smul_apply,
    WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

set_option maxHeartbeats 600000 in
/-- A bounded smooth orbifold scalar preserves the literal original order-zero
core. This supplies actual core values for later cutoff and body multipliers. -/
theorem original_zero_order_core_scalar_multiplication
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (φ : ASDGeometry.Complement G → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → ASDDomains.OrbifoldScalar E atlas φ →
      (∃ M : ℝ, ∀ p, ‖φ p‖ ≤ M) →
    ∀ (degree : ℕ) (a : ASDDomains.OrbifoldCore E J atlas g μ A D degree 0),
    ∃ b : ASDDomains.OrbifoldCore E J atlas g μ A D degree 0,
      b.val.val = fun p => φ p • a.val.val p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D φ hφ hφo hbd degree a
  obtain ⟨M,hM⟩ := hbd
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  have hm : Measurable φ := hφ.continuous.measurable
  have hmem : MemLp (fun p => φ p •
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0 p) 2 μ := by
    apply (a.val.property.2 0).of_le_mul (c := M)
      (hm.aestronglyMeasurable.smul (a.val.property.2 0).aestronglyMeasurable)
    exact Eventually.of_forall fun p => by
      change ‖φ p • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0 p‖ ≤ M * _
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM p) (norm_nonneg _)
  refine ⟨⟨⟨fun p => φ p • a.val.val p,
    original_smooth_scalar_mul_tensor E J φ hφ degree a.val.val a.val.property.1,?_⟩,
    original_orbifold_scalar_mul_tensor E atlas φ hφo degree a.val.val a.property⟩,rfl⟩
  intro j
  have hj : j = 0 := Fin.ext (by have h := j.isLt; omega)
  subst j
  have he := funext (original_zero_jet_variable_scalar_mul E J g A D φ degree a.val.val)
  exact (congrArg (fun f => MemLp f 2 μ) he).mpr hmem

#print axioms original_smooth_scalar_mul_tensor
#print axioms original_zero_jet_variable_scalar_mul
#print axioms original_zero_order_core_scalar_multiplication
run_cmd Lean.logInfo "AGY30:ORIGINAL_BOUNDED_ORBIFOLD_WEIGHT_PRESERVES_ZERO_ORDER_CORE_NOT_PASS"
end OriginalSmoothWeightMultiplication

section BoundedRealScalarMultipliers
universe w
variable {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 300000 in
/-- The actual pointwise scalar multiplier on coefficient L2. -/
theorem bounded_real_scalar_L2_multiplier (m : P → ℝ) (hm : Measurable m)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ p, ‖m p‖ ≤ C) :
    ∃ T : Lp F 2 μ →L[ℝ] Lp F 2 μ,
      ‖T‖ ≤ C ∧ ∀ x, (fun p => T x p) =ᵐ[μ] fun p => m p • x p := by
  have hx (x : Lp F 2 μ) : MemLp (fun p => m p • x p) 2 μ :=
    (Lp.memLp x).of_le_mul (c := C)
      (hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable x))
      (Eventually.of_forall fun p => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _))
  let T : Lp F 2 μ → Lp F 2 μ := fun x => (hx x).toLp _
  have hv (x : Lp F 2 μ) : (fun p => T x p) =ᵐ[μ] fun p => m p • x p := (hx x).coeFn_toLp
  let L : Lp F 2 μ →ₗ[ℝ] Lp F 2 μ := {
    toFun := T
    map_add' := by
      intro x y
      apply Lp.ext
      filter_upwards [hv (x+y),hv x,hv y,Lp.coeFn_add x y,Lp.coeFn_add (T x) (T y)]
        with p hxy hx hy ha hb
      simp only [Pi.add_apply] at ha hb
      rw [hxy,hb,ha,smul_add,hx,hy]
    map_smul' := by
      intro c x
      apply Lp.ext
      filter_upwards [hv (c • x),hv x,Lp.coeFn_smul c x,Lp.coeFn_smul c (T x)]
        with p hcx hx ha hb
      change T (c • x) p = (c • T x) p
      simp only [Pi.smul_apply] at ha hb
      rw [hcx,hb,ha,hx,smul_comm] }
  have hn (x : Lp F 2 μ) : ‖L x‖ ≤ C * ‖x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv x] with p hp
    rw [show L x p = T x p from rfl,hp,norm_smul]
    exact mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)
  exact ⟨L.mkContinuous C hn,L.mkContinuous_norm_le hC hn,hv⟩

end BoundedRealScalarMultipliers

section OriginalZeroOrderCoefficientClosure

set_option maxHeartbeats 300000 in
/-- The coefficient range is exactly the closure of the same original
orbifold-core coefficients, without an ambient-L2 surjectivity assumption. -/
theorem original_zero_order_coefficient_range_closure :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (degree : ℕ),
      Set.range (ASDDomains.zeroJet E J atlas g μ A D degree 0) =
        closure (Set.range fun a : ASDDomains.OrbifoldCore E J atlas g μ A D degree 0 =>
          ASDDomains.zeroJet E J atlas g μ A D degree 0
            (ASDDomains.ofCore E J atlas g μ A D degree 0 a)) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D degree
  have hz := (original_zero_order_zeroJet_closed_embedding E J atlas g μ A D degree).2
  apply Set.Subset.antisymm
  · rintro y ⟨x,rfl⟩
    have hx := mem_closure_image
      (f := fun v : ASDDomains.JetSpace μ degree 0 => v 0)
      (PiLp.continuous_apply 2 _ (0 : Fin 1)).continuousAt x.property
    change x.val 0 ∈ closure ((fun v : ASDDomains.JetSpace μ degree 0 => v 0) ''
      Set.range (ASDDomains.jetMap E J atlas g μ A D degree 0)) at hx
    rw [← Set.range_comp] at hx
    exact hx
  · apply closure_minimal _ hz.isClosed_range
    rintro y ⟨a,rfl⟩
    exact ⟨ASDDomains.ofCore E J atlas g μ A D degree 0 a,rfl⟩

#print axioms bounded_real_scalar_L2_multiplier
#print axioms original_zero_order_coefficient_range_closure
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_ZERO_ORDER_COEFFICIENT_CLOSURE_NOT_PASS"
end OriginalZeroOrderCoefficientClosure

section OriginalZeroOrderClosedMultiplier

set_option maxHeartbeats 600000 in
/-- The actual bounded coefficient multiplier preserves exactly the original
order-zero completion, by smooth-core preservation and closure. -/
theorem original_zero_order_coefficient_multiplier_preserves_range :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (φ : ASDGeometry.Complement G → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → ASDDomains.OrbifoldScalar E atlas φ →
    ∀ (M : ℝ), 0 ≤ M → (∀ p, ‖φ p‖ ≤ M) → ∀ degree : ℕ,
    ∃ T : Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension)
        degree 0) 2 μ →L[ℝ]
        Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree 0) 2 μ,
      ‖T‖ ≤ M ∧
      (∀ x, (fun p => T x p) =ᵐ[μ] fun p => φ p • x p) ∧
      MapsTo T (Set.range (ASDDomains.zeroJet E J atlas g μ A D degree 0))
        (Set.range (ASDDomains.zeroJet E J atlas g μ A D degree 0)) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν omega atlas g μ A D φ hφ hφo M hM hbd degree
  let H := Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree 0) 2 μ
  obtain ⟨T,hTnorm,hTval⟩ := bounded_real_scalar_L2_multiplier μ (F :=
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) degree 0)
    φ hφ.continuous.measurable M hM hbd
  let coeff := fun a : ASDDomains.OrbifoldCore E J atlas g μ A D degree 0 =>
    ASDDomains.zeroJet E J atlas g μ A D degree 0
      (ASDDomains.ofCore E J atlas g μ A D degree 0 a)
  have hcore : MapsTo T (Set.range coeff) (Set.range coeff) := by
    rintro y ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := original_zero_order_core_scalar_multiplication E J atlas g μ A D φ hφ hφo
      ⟨M,hbd⟩ degree a
    refine ⟨b,?_⟩
    symm
    apply Lp.ext
    have hca : (fun p => coeff a p) =ᵐ[μ]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
          ASDDomains.coefficientBasis (fun _ => 1) a.val.val 0 := (a.val.property.2 0).coeFn_toLp
    have hcb : (fun p => coeff b p) =ᵐ[μ]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
          ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0 := (b.val.property.2 0).coeFn_toLp
    filter_upwards [hTval (coeff a),hca,hcb] with p hp hpa hpb
    rw [hp,hpa,hpb]
    have hjet := congrArg (fun t => CovariantSobolev.weightedJet ASDAdjoint.AdjointModel
      g D.val ASDDomains.coefficientBasis (fun _ => 1) t 0 p) hb
    exact (hjet.trans (original_zero_jet_variable_scalar_mul E J g A D φ degree a.val.val p)).symm
  have hcl := hcore.closure T.continuous
  have hr := original_zero_order_coefficient_range_closure E J atlas g μ A D degree
  refine ⟨T,hTnorm,hTval,?_⟩
  intro y hy
  have hy' : y ∈ closure (Set.range coeff) := (congrArg (fun S : Set H => y ∈ S) hr).mp hy
  exact (congrArg (fun S : Set H => T y ∈ S) hr).mpr (hcl hy')

#print axioms original_zero_order_coefficient_multiplier_preserves_range
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_ZERO_ORDER_MULTIPLIER_PRESERVES_CLOSED_RANGE_NOT_PASS"
end OriginalZeroOrderClosedMultiplier

section OriginalZeroOrderCarrierMultiplier

set_option maxHeartbeats 300000 in
theorem original_tensor_variable_scalar_readout
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (m : ASDGeometry.Complement G → ℝ) (degree : ℕ)
      (T : ASDAdjoint.CovariantTensor E degree) (p : ASDGeometry.Complement G),
      CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) (fun q => m q • T q) p =
      m p • CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) T p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g m degree T p
  apply WithLp.ofLp_injective 2
  funext index
  simp only [CovariantWeakSobolev.weightedTensor, ContinuousMultilinearMap.smul_apply,
    CovariantSobolev.metricFiberCoefficient, map_smul, Finsupp.smul_apply,
    WithLp.ofLp_smul, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul, one_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

set_option maxHeartbeats 600000 in
/-- The multiplier acts on the same supplied original carrier. Its coefficient
formula is actual multiplication, and membership follows from core closure. -/
theorem original_zero_order_carrier_scalar_multiplier :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ) (degree : ℕ)
      (w : ASDGeometry.Complement G → ℝ), (∀ p, w p ≠ 0) →
    ∀ (Y : Type v) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (enc : Y ≃ₜ ASDDomains.Sobolev E J atlas g μ A D degree 0)
      (read : Y → ASDAdjoint.CovariantTensor E degree),
      (∀ y, ASDDomains.PhysicalRealization E J atlas g μ A D degree 0 w (enc y) (read y)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∀ (m : ASDGeometry.Complement G → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ m → ASDDomains.OrbifoldScalar E atlas m →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖m p‖ ≤ C) →
    ∃ M : Y →L[ℝ] Y, ∀ y,
      ((fun p => ASDDomains.zeroJet E J atlas g μ A D degree 0 (enc (M y)) p) =ᵐ[μ]
        fun p => m p • ASDDomains.zeroJet E J atlas g μ A D degree 0 (enc y) p) ∧
      ASDDomains.PhysicalRealization E J atlas g μ A D degree 0 w (enc (M y))
        (fun p => m p • read y p) := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D hμ degree w hw Y _ _ _ enc read hPhys hlin m hm hmo hbd
  obtain ⟨C,hC,hCb⟩ := hbd
  obtain ⟨Z,W,dual,hZi,hZclosed,hZval,hW,hdual,hWnorm⟩ :=
    original_zero_order_carrier_has_coefficient_dual E J atlas g μ A D hμ degree w hw
      Y enc read hPhys hlin
  obtain ⟨T,hTnorm,hTval,hTrange⟩ := original_zero_order_coefficient_multiplier_preserves_range
    E J atlas g μ A D m hm hmo C hC hCb degree
  have hr : Set.range Z = Set.range (ASDDomains.zeroJet E J atlas g μ A D degree 0) := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨enc y,(hZval y).symm⟩
    · rintro ⟨u,rfl⟩
      refine ⟨enc.symm u,?_⟩
      exact (hZval (enc.symm u)).trans
        (congrArg (ASDDomains.zeroJet E J atlas g μ A D degree 0) (enc.apply_symm_apply u))
  have hTZ : MapsTo T (Set.range Z) (Set.range Z) := by
    rw [hr]
    exact hTrange
  let M := W.comp (T.comp Z)
  have hval (y : Y) : Z (M y) = T (Z y) := by
    obtain ⟨z,hz⟩ := hTZ ⟨y,rfl⟩
    change Z (W (T (Z y))) = T (Z y)
    rw [← hz]
    exact congrArg Z (DFunLike.congr_fun hW z)
  refine ⟨M,?_⟩
  intro y
  have hy := hTval (Z y)
  have he : ASDDomains.zeroJet E J atlas g μ A D degree 0 (enc (M y)) = T (Z y) :=
    (hZval (M y)).symm.trans (hval y)
  have hcoef : (fun p => ASDDomains.zeroJet E J atlas g μ A D degree 0 (enc (M y)) p) =ᵐ[μ]
      fun p => m p • ASDDomains.zeroJet E J atlas g μ A D degree 0 (enc y) p := by
    rw [he,← hZval y]
    exact hy
  refine ⟨hcoef,?_⟩
  change (fun p => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
    ASDDomains.coefficientBasis (fun _ => 1) (fun q => m q • read y q) p) =ᵐ[μ] _
  filter_upwards [hPhys y,hcoef] with p hp hcp
  calc
    _ = m p • CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
        ASDDomains.coefficientBasis (fun _ => 1) (read y) p :=
      original_tensor_variable_scalar_readout E J g m degree (read y) p
    _ = m p • (w p • ASDDomains.zeroJet E J atlas g μ A D degree 0 (enc y) p) :=
      congrArg (fun v => m p • v) hp
    _ = w p • (m p • ASDDomains.zeroJet E J atlas g μ A D degree 0 (enc y) p) :=
      smul_comm _ _ _
    _ = w p • ASDDomains.zeroJet E J atlas g μ A D degree 0 (enc (M y)) p :=
      congrArg (fun v => w p • v) hcp.symm

#print axioms original_tensor_variable_scalar_readout
#print axioms original_zero_order_carrier_scalar_multiplier
run_cmd Lean.logInfo "AGY30:ACTUAL_MULTIPLIER_ON_THE_SAME_ORIGINAL_Y_CARRIER_NOT_PASS"
end OriginalZeroOrderCarrierMultiplier

section SameOriginalScalarWeightMultiplier

set_option maxHeartbeats 600000 in
/-- On the actual Raw scalar carrier, bounded smooth orbifold multiplication
has precisely the original physical value almost everywhere. -/
theorem same_original_scalar_bounded_multiplier
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    S.GeometryConditions → (∀ p, S.weight p ≠ 0) →
    ∀ (Y : Type v) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (enc : Y ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 0)
      (read : Y → ASDAdjoint.CovariantTensor S.bundle 0),
      (∀ y, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 0 S.weight (enc y) (read y)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∀ (m : ASDGeometry.Complement S.completion → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ m → ASDDomains.OrbifoldScalar S.bundle S.atlas m →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖m p‖ ≤ C) →
    ∃ M : Y →L[ℝ] Y, ∀ y, ∀ᵐ p ∂S.measure, read (M y) p = m p • read y p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hG hw Y _ _ _ enc read hPhys hlin m hm hmo hbd
  obtain ⟨M,hM⟩ := original_zero_order_carrier_scalar_multiplier S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hG.volume 0 S.weight hw
    Y enc read hPhys hlin m hm hmo hbd
  refine ⟨M,?_⟩
  intro y
  exact original_scalar_physical_representative_unique S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 S.weight
    (enc (M y)) (read (M y)) (fun p => m p • read y p) (hPhys (M y)) (hM y).2

set_option maxHeartbeats 300000 in
/-- The original end rescaling itself acts on the same original zero-order
carrier, with its prescribed incoming exponential and outgoing constant values. -/
theorem same_original_end_weight_zero_order_multiplier
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
    ∀ (Y : Type v) [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (enc : Y ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 0)
      (read : Y → ASDAdjoint.CovariantTensor S.bundle 0),
      (∀ y, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 0 S.weight (enc y) (read y)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ M : Y →L[ℝ] Y, ∀ y, ∀ᵐ p ∂S.measure, read (M y) p = S.weight p • read y p := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro hG hweight Y _ _ _ enc read hPhys hlin
  have hφ : ASDDomains.EndRescalingCondition (G := S.completion) (fun e : Bool => e = false)
      S.delta S.weight := hweight.1
  apply same_original_scalar_bounded_multiplier S hG (fun p => (hφ.2.1 p).1.ne')
    Y enc read hPhys hlin S.weight hφ.1 hweight.2
  refine ⟨1,by norm_num,?_⟩
  intro p
  exact (Real.norm_of_nonneg (hφ.2.1 p).1.le).trans_le (hφ.2.1 p).2

#print axioms same_original_scalar_bounded_multiplier
#print axioms same_original_end_weight_zero_order_multiplier
run_cmd Lean.logInfo "AGY30:SAME_RAW_ORIGINAL_Y_WEIGHT_MULTIPLIER_PHYSICAL_VALUE_NOT_PASS"
end SameOriginalScalarWeightMultiplier

section ActualAffineAdjointConnectionDifference

set_option maxHeartbeats 300000 in
/-- The actual affine connection changes the original adjoint derivative by
the literal endomorphism commutator. This is an identity on original sections. -/
theorem actual_adjoint_derivative_action_affine_difference
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    (A : E.NativeConnection) (a : ASDAdjoint.CovariantTensor E 1)
    (T : ASDAdjoint.Section E) (s : ASDAdjoint.OriginalSection E)
    (p : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) p) :
    ASDAdjoint.derivativeAction E (ASDAdjoint.addToConnection E A a) T s p v =
      ASDAdjoint.derivativeAction E A T s p v +
        ASDAdjoint.AdjointFiber.toEnd _ (a p (fun _ => v))
          (ASDAdjoint.AdjointFiber.toEnd _ (T p) (s p)) -
        ASDAdjoint.AdjointFiber.toEnd _ (T p)
          (ASDAdjoint.AdjointFiber.toEnd _ (a p (fun _ => v)) (s p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  simp only [ASDAdjoint.derivativeAction, ASDAdjoint.addToConnection_apply, map_add]
  abel

set_option maxHeartbeats 300000 in
/-- The native derivatives of the same reference and shifted connection obey
the same commutator identity on every original smooth test section. -/
theorem actual_native_adjoint_affine_difference
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
    (a : ASDAdjoint.CovariantTensor E 1)
    (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E A a)) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (T : ASDAdjoint.Section E) (s : ASDAdjoint.OriginalSection E),
      ASDAdjoint.SmoothSection E J T → ASDAdjoint.SmoothOriginalSection E s →
    ∀ (p : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) p),
      ASDAdjoint.AdjointFiber.toEnd _ (DA.val T p v) (s p) =
        ASDAdjoint.AdjointFiber.toEnd _ (D.val T p v) (s p) +
          ASDAdjoint.AdjointFiber.toEnd _ (a p (fun _ => v))
            (ASDAdjoint.AdjointFiber.toEnd _ (T p) (s p)) -
          ASDAdjoint.AdjointFiber.toEnd _ (T p)
            (ASDAdjoint.AdjointFiber.toEnd _ (a p (fun _ => v)) (s p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T s hT hs p v
  exact (DA.property.2 T s hT hs p v).trans
    ((actual_adjoint_derivative_action_affine_difference E A a T s p v).trans
      (congrArg (fun z => z +
        ASDAdjoint.AdjointFiber.toEnd _ (a p (fun _ => v))
          (ASDAdjoint.AdjointFiber.toEnd _ (T p) (s p)) -
        ASDAdjoint.AdjointFiber.toEnd _ (T p)
          (ASDAdjoint.AdjointFiber.toEnd _ (a p (fun _ => v)) (s p)))
        (D.property.2 T s hT hs p v).symm))

#print axioms actual_adjoint_derivative_action_affine_difference
#print axioms actual_native_adjoint_affine_difference
run_cmd Lean.logInfo "AGY30:ACTUAL_REFERENCE_SHIFT_ADJOINT_COMMUTATOR_IDENTITY_NOT_PASS"
end ActualAffineAdjointConnectionDifference

section ActualNativeWeightDerivative

set_option maxHeartbeats 300000 in
/-- Exact native covariant Leibniz formula for multiplication before taking
the derivative. The scalar differential is the actual manifold differential. -/
theorem actual_native_scalar_weight_leibniz
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (p : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) p),
      D.val (fun q => φ q • T q) p v = φ p • D.val T p v +
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ p))
          ((mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ p) v)) • T p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro φ hφ T hT p v
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
    (fun q => (⟨q,T q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) at hT
  have hh := D.val.isCovariantDerivativeOnUniv.leibniz
    ((hT.mdifferentiable (by simp)) p) ((hφ.mdifferentiable (by simp)) p)
  have hv := congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] ASDAdjoint.Fiber E p => L v) hh
  change D.val (fun q => φ q • T q) p v = _ at hv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, mvfderiv] at hv
  convert hv using 1
  rfl

set_option maxHeartbeats 300000 in
/-- The exact normalized first-derivative lower term uses the same positive
weight and its actual scalar differential, without a comparison-norm convention. -/
theorem actual_native_normalized_scalar_weight_derivative
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (p : ASDGeometry.Complement G), φ p ≠ 0 → ∀ v : TangentSpace (𝓡 4) p,
      (φ p)⁻¹ • D.val (fun q => φ q • T q) p v = D.val T p v +
        (((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ p))
          ((mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ p) v)) / φ p) • T p := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro φ hφ T hT p hp v
  have hh := actual_native_scalar_weight_leibniz E J A D φ hφ T hT p v
  have hv := congrArg (fun z => (φ p)⁻¹ • z) hh
  simpa only [smul_add,smul_smul,inv_mul_cancel₀ hp,one_smul,div_eq_mul_inv,mul_comm] using hv

#print axioms actual_native_scalar_weight_leibniz
#print axioms actual_native_normalized_scalar_weight_derivative
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_NORMALIZED_WEIGHT_FIRST_DERIVATIVE_NOT_PASS"
end ActualNativeWeightDerivative

section CompactNormalizedWeightCoefficients

set_option maxHeartbeats 300000 in
/-- Every coefficient f^{-1} D^j f needed by finite-order conjugation has
an actual compact-source multilinear bound for the same positive lift. -/
theorem positive_weight_compact_normalized_jet_bounds
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U K : Set E} {f : E → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hp : ∀ z ∈ U, 0 < f z) (hK : IsCompact K) (hKU : K ⊆ U) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j ≤ k, ∀ z ∈ K, ∀ v : Fin j → E,
      ‖(f z)⁻¹ * iteratedFDeriv ℝ j f z v‖ ≤ C * ∏ i, ‖v i‖ := by
  obtain ⟨B,hB,hbound⟩ := positive_weight_compact_all_jet_bounds hU hf hp hK hKU k
  refine ⟨B^2,sq_pos_of_pos hB,?_⟩
  intro j hj z hz v
  have hi : ‖(f z)⁻¹‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using (hbound 0 (Nat.zero_le k) z hz).2.1
  have hd := (hbound j hj z hz).1
  have hv := (iteratedFDeriv ℝ j f z).le_opNorm v
  have hn : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg fun i hi => norm_nonneg _
  rw [norm_mul]
  calc
    _ ≤ B * (‖iteratedFDeriv ℝ j f z‖ * ∏ i, ‖v i‖) :=
      mul_le_mul hi hv (norm_nonneg _) hB.le
    _ ≤ B * (B * ∏ i, ‖v i‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hn) hB.le
    _ = B^2 * ∏ i, ‖v i‖ := by ring

#print axioms positive_weight_compact_normalized_jet_bounds
run_cmd Lean.logInfo "AGY30:SAME_POSITIVE_LIFT_NORMALIZED_FINITE_JET_COEFFICIENT_BOUNDS_NOT_PASS"
end CompactNormalizedWeightCoefficients

section ActualScalarFirstJetWeight

set_option maxHeartbeats 300000 in
theorem original_smooth_scalar_tensor_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.SmoothSection E J (fun p => T p 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT
  let Y : Fin 0 → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) := Fin.elim0
  have hh := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT Set.univ isOpen_univ Y
    (fun j => Fin.elim0 j)
  have he : (fun p => (⟨p,T p (fun j => Y j p)⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) =
      (fun p => (⟨p,T p 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) := by
    funext p
    exact congrArg (fun v => (⟨p,T p v⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
      (Subsingleton.elim _ _)
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
    (fun p => (⟨p,T p 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
  rw [← he]
  exact contMDiffOn_univ.mp hh

set_option maxHeartbeats 300000 in
/-- The original scalar first covariant jet is the actual native derivative;
the empty old-slot LC correction vanishes. -/
theorem actual_scalar_first_jet_is_native_derivative
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (T : ASDAdjoint.CovariantTensor E 0) (p : ASDGeometry.Complement G)
      (v : Fin 1 → TangentSpace (𝓡 4) p),
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p v =
        D.val (fun q => T q 0) p (v 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T p v
  simp only [CovariantSobolev.jetAt, CovariantSobolev.iteratedCovariantJet,
    CovariantSobolev.covariantStep, CovariantSobolev.tensorRank, Fin.sum_univ_zero,
    sub_zero, FiberBundle.extend_apply_self]
  have he : (fun q => T q (fun i : Fin 0 => FiberBundle.extend (Model 4) (v i.succ) q)) =
      (fun q => T q 0) := by
    funext q
    exact congrArg (T q) (Subsingleton.elim _ _)
  exact congrArg (fun s => D.val s p (v 0)) he

set_option maxHeartbeats 300000 in
/-- Exact multiplication-before-differentiation in the same scalar jet used
by the original Sobolev norm. -/
theorem actual_scalar_first_jet_weight_leibniz
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (p : ASDGeometry.Complement G) (v : Fin 1 → TangentSpace (𝓡 4) p),
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (fun q => φ q • T q) 1 p v =
        φ p • CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p v +
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ p))
          ((mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ p) (v 0))) • T p 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro φ hφ T hT p v
  rw [actual_scalar_first_jet_is_native_derivative E J g A D,
    actual_scalar_first_jet_is_native_derivative E J g A D]
  exact actual_native_scalar_weight_leibniz E J A D φ hφ (fun q => T q 0)
    (original_smooth_scalar_tensor_section E J T hT) p (v 0)

#print axioms original_smooth_scalar_tensor_section
#print axioms actual_scalar_first_jet_is_native_derivative
#print axioms actual_scalar_first_jet_weight_leibniz
run_cmd Lean.logInfo "AGY30:ACTUAL_SCALAR_FIRST_JET_NATIVE_WEIGHT_LEIBNIZ_NOT_PASS"
end ActualScalarFirstJetWeight

section ActualCovariantTensorWeightStep

set_option maxHeartbeats 600000 in
/-- The actual native covariant tensor derivative has the exact scalar product
rule, including all original Levi-Civita correction slots. -/
theorem actual_covariant_tensor_step_weight_leibniz
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (degree : ℕ) (T : ASDAdjoint.CovariantTensor E degree),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (p : ASDGeometry.Complement G)
      (Y : Fin (degree+1) → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      (∀ i, MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun q => (⟨q,Y i q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) p) →
      CovariantSobolev.covariantStep ASDAdjoint.AdjointModel g D.val degree
        (fun X q => φ q • T q (fun i => X i q)) Y p =
      φ p • CovariantSobolev.covariantStep ASDAdjoint.AdjointModel g D.val degree
        (fun X q => T q (fun i => X i q)) Y p +
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ p))
        ((mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ p) (Y 0 p))) • T p (fun i => Y i.succ p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro φ hφ degree T hT p Y hY
  let tail : Fin degree → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G) :=
    fun i => Y i.succ
  have hσ := AdjointTensorEvaluation.tensorEvaluation_mdiffAt E J T hT p tail (fun i => hY i.succ)
  have hl := D.val.isCovariantDerivativeOnUniv.leibniz hσ
    ((hφ.mdifferentiable (by simp)) p)
  have hv := congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] ASDAdjoint.Fiber E p => L (Y 0 p)) hl
  change D.val (fun q => φ q • T q (fun i => tail i q)) p (Y 0 p) = _ at hv
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, mvfderiv] at hv
  change D.val (fun q => φ q • T q (fun i => tail i q)) p (Y 0 p) -
    (∑ i : Fin degree, φ p • T p (fun j =>
      (Function.update tail i (CovariantSobolev.leviCivitaFormula g (tail i) (Y 0))) j p)) = _
  rw [hv,← Finset.smul_sum]
  change (φ p • D.val (fun q => T q (fun i => tail i q)) p (Y 0 p) + _) -
    φ p • (∑ i : Fin degree, T p (fun j =>
      (Function.update tail i (CovariantSobolev.leviCivitaFormula g (tail i) (Y 0))) j p)) =
    φ p • (D.val (fun q => T q (fun i => tail i q)) p (Y 0 p) -
      ∑ i : Fin degree, T p (fun j =>
        (Function.update tail i (CovariantSobolev.leviCivitaFormula g (tail i) (Y 0))) j p)) + _
  rw [smul_sub]
  exact add_sub_right_comm _ _ _

#print axioms actual_covariant_tensor_step_weight_leibniz
run_cmd Lean.logInfo "AGY30:ACTUAL_ALL_TENSOR_SLOTS_NATIVE_SCALAR_PRODUCT_STEP_NOT_PASS"
end ActualCovariantTensorWeightStep

section ActualFirstJetWeightCoefficientMaps

/-- The zeroth-to-first coefficient term induced by the actual four directional
derivatives of a scalar multiplier. -/
def scalarFirstJetProductLower (r : ℕ) (a : Fin 4 → ℝ) :
    CovariantSobolev.JetValue (n := 4) (r := r) 0 0 →L[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := r) 0 1 := by
  let L : CovariantSobolev.JetValue (n := 4) (r := r) 0 0 →ₗ[ℝ]
      CovariantSobolev.JetValue (n := 4) (r := r) 0 1 := {
    toFun := fun u => WithLp.toLp 2 fun idx : (Fin 1 → Fin 4) × Fin r =>
      a (idx.1 0) * u (Fin.elim0,idx.2)
    map_add' := by
      intro u v
      apply PiLp.ext
      intro idx
      change a (idx.1 (0 : Fin 1)) * (u (Fin.elim0,idx.2)+v (Fin.elim0,idx.2)) = _
      exact mul_add _ _ _
    map_smul' := by
      intro c u
      apply PiLp.ext
      intro idx
      change a (idx.1 (0 : Fin 1)) * (c * u (Fin.elim0,idx.2)) =
        c * (a (idx.1 (0 : Fin 1))*u (Fin.elim0,idx.2))
      ring }
  exact L.toContinuousLinearMap

theorem scalarFirstJetProductLower_value (r : ℕ) (a : Fin 4 → ℝ)
    (u : CovariantSobolev.JetValue (n := 4) (r := r) 0 0)
    (idx : (Fin 1 → Fin 4) × Fin r) :
    scalarFirstJetProductLower r a u idx = a (idx.1 0) * u (Fin.elim0,idx.2) := rfl

set_option maxHeartbeats 300000 in
theorem original_metric_fiber_coefficient_two_smul
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (p : ASDGeometry.Complement G) (u v : ASDAdjoint.Fiber E p) (a b : ℝ)
      (i : Fin ASDDomains.coefficientDimension),
      CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        p (a • u+b • v) i =
      a * CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis p u i +
      b * CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis p v i := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro p u v a b i
  simp only [CovariantSobolev.metricFiberCoefficient,map_add,map_smul,Finsupp.add_apply,
    Finsupp.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> ring

set_option maxHeartbeats 300000 in
theorem original_scalar_zero_jet_coefficient
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (T : ASDAdjoint.CovariantTensor E 0) (p : ASDGeometry.Complement G)
      (idx : (Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) T 0 p idx =
      CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel ASDDomains.coefficientBasis
        p (T p 0) idx.2 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T p idx
  simp only [CovariantSobolev.weightedJet,CovariantSobolev.jetAt,
    CovariantSobolev.iteratedCovariantJet,PiLp.toLp_apply,one_mul]
  exact congrArg (fun v => CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis p (T p v) idx.2) (Subsingleton.elim _ _)

#print axioms scalarFirstJetProductLower
#print axioms original_metric_fiber_coefficient_two_smul
#print axioms original_scalar_zero_jet_coefficient
run_cmd Lean.logInfo "AGY30:ACTUAL_WEIGHT_FIRST_JET_LOWER_COEFFICIENT_MAPS_NOT_PASS"
end ActualFirstJetWeightCoefficientMaps

section ActualFirstJetWeightCoefficientIdentity

set_option maxHeartbeats 600000 in
/-- Exact first-jet multiplication in the literal metric-adjusted coordinates
of the original Sobolev norm. The lower term reads the original zeroth jet. -/
theorem actual_scalar_weight_first_jet_coefficient_identity
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ p : ASDGeometry.Complement G,
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) (fun q => φ q • T q) 1 p =
      φ p • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T 1 p +
      scalarFirstJetProductLower ASDDomains.coefficientDimension
        (fun i => (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ p))
          ((mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ p) (CovariantSobolev.metricFrame g p i)))
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
          (fun _ => 1) T 0 p) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro φ hφ T hT p
  let a : Fin 4 → ℝ := fun i => (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ p))
    ((mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ p) (CovariantSobolev.metricFrame g p i))
  apply PiLp.ext
  intro idx
  let v : Fin 1 → TangentSpace (𝓡 4) p := fun j => CovariantSobolev.metricFrame g p (idx.1 j)
  have hjet := actual_scalar_first_jet_weight_leibniz E J g A D φ hφ T hT p v
  have hc := congrArg (fun u => CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
    ASDDomains.coefficientBasis p u idx.2) hjet
  have hlin := original_metric_fiber_coefficient_two_smul E J p
    (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p v) (T p 0)
    (φ p) (a (idx.1 (0 : Fin 1))) idx.2
  have h0 := original_scalar_zero_jet_coefficient E J g A D T p (Fin.elim0,idx.2)
  have hlo : scalarFirstJetProductLower ASDDomains.coefficientDimension a
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T 0 p) idx =
      a (idx.1 (0 : Fin 1)) * CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
        ASDDomains.coefficientBasis p (T p 0) idx.2 :=
    congrArg (fun z => a (idx.1 (0 : Fin 1)) * z) h0
  change 1 * CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis p
      (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val (fun q => φ q • T q) 1 p v) idx.2 =
    φ p * (1 * CovariantSobolev.metricFiberCoefficient ASDAdjoint.AdjointModel
      ASDDomains.coefficientBasis p
      (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1 p v) idx.2) +
    scalarFirstJetProductLower ASDDomains.coefficientDimension a
      (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T 0 p) idx
  rw [hlo,one_mul,one_mul]
  exact hc.trans hlin

#print axioms actual_scalar_weight_first_jet_coefficient_identity
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_WEIGHT_FIRST_JET_METRIC_COEFFICIENT_IDENTITY_NOT_PASS"
end ActualFirstJetWeightCoefficientIdentity

section BoundedOriginalCoefficientOperatorMultipliers
universe w w'

set_option maxHeartbeats 300000 in
/-- Pointwise bounded operators between the actual coefficient fibers induce
an L2 operator with the same pointwise values and bound. -/
theorem bounded_real_operator_L2_multiplier
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type w'} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : P → F →L[ℝ] H) (hQ : AEStronglyMeasurable Q μ)
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ p, ‖Q p‖ ≤ M) :
    ∃ R : Lp F 2 μ →L[ℝ] Lp H 2 μ, ‖R‖ ≤ M ∧
      ∀ u, (fun p => R u p) =ᵐ[μ] fun p => Q p (u p) := by
  have hm (u : Lp F 2 μ) : MemLp (fun p => Q p (u p)) 2 μ :=
    (Lp.memLp u).of_le_mul (c := M)
      ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := H)).continuous.comp_aestronglyMeasurable
        (hQ.prodMk (Lp.aestronglyMeasurable u)))
      (Eventually.of_forall fun p => ((Q p).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _)))
  let m : Lp F 2 μ → Lp H 2 μ := fun u => (hm u).toLp _
  have hv (u : Lp F 2 μ) : (fun p => m u p) =ᵐ[μ] fun p => Q p (u p) := (hm u).coeFn_toLp
  let q : Lp F 2 μ →ₗ[ℝ] Lp H 2 μ := {
    toFun := m
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [hv (u+v),hv u,hv v,Lp.coeFn_add u v,Lp.coeFn_add (m u) (m v)]
        with p h1 h2 h3 h4 h5
      change m (u+v) p = (m u+m v) p
      simp only [Pi.add_apply] at h4 h5
      rw [h1,h5,h4,map_add,h2,h3]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [hv (c • u),hv u,Lp.coeFn_smul c u,Lp.coeFn_smul c (m u)]
        with p h1 h2 h3 h4
      change m (c • u) p = (c • m u) p
      simp only [Pi.smul_apply] at h3 h4
      rw [h1,h4,h3,map_smul,h2] }
  have hnorm (u : Lp F 2 μ) : ‖q u‖ ≤ M * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hv u] with p hp
    rw [show q u p = m u p from rfl,hp]
    exact ((Q p).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb p) (norm_nonneg _))
  exact ⟨q.mkContinuous M hnorm,q.mkContinuous_norm_le hM hnorm,hv⟩

#print axioms bounded_real_operator_L2_multiplier
end BoundedOriginalCoefficientOperatorMultipliers

section FirstJetLowerCoefficientFamily

/-- The first-jet product lower term depends linearly and continuously on its
four actual directional scalar coefficients. -/
def scalarFirstJetProductLowerFamily (r : ℕ) :
    (Fin 4 → ℝ) →L[ℝ]
      (CovariantSobolev.JetValue (n := 4) (r := r) 0 0 →L[ℝ]
        CovariantSobolev.JetValue (n := 4) (r := r) 0 1) := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ]
      (CovariantSobolev.JetValue (n := 4) (r := r) 0 0 →L[ℝ]
        CovariantSobolev.JetValue (n := 4) (r := r) 0 1) := {
    toFun := scalarFirstJetProductLower r
    map_add' := by
      intro a b
      apply ContinuousLinearMap.ext
      intro u
      apply PiLp.ext
      intro idx
      change (a (idx.1 (0 : Fin 1))+b (idx.1 (0 : Fin 1))) * u (Fin.elim0,idx.2) =
        a (idx.1 (0 : Fin 1))*u (Fin.elim0,idx.2)+b (idx.1 (0 : Fin 1))*u (Fin.elim0,idx.2)
      ring
    map_smul' := by
      intro c a
      apply ContinuousLinearMap.ext
      intro u
      apply PiLp.ext
      intro idx
      change (c*a (idx.1 (0 : Fin 1)))*u (Fin.elim0,idx.2) =
        c*(a (idx.1 (0 : Fin 1))*u (Fin.elim0,idx.2))
      ring }
  exact L.toContinuousLinearMap

theorem scalarFirstJetProductLowerFamily_value (r : ℕ) (a : Fin 4 → ℝ) :
    scalarFirstJetProductLowerFamily r a = scalarFirstJetProductLower r a := rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 300000 in
theorem actual_bounded_first_jet_lower_L2_operator
    {P : Type u} [MeasurableSpace P] (μ : Measure P)
    (r : ℕ) (a : P → Fin 4 → ℝ) (ha : Measurable a)
    (D : ℝ) (hD : 0 ≤ D) (hb : ∀ p, ‖a p‖ ≤ D) :
    ∃ T : Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 0) 2 μ →L[ℝ]
        Lp (CovariantSobolev.JetValue (n := 4) (r := r) 0 1) 2 μ,
      ‖T‖ ≤ ‖scalarFirstJetProductLowerFamily r‖ * D ∧
      ∀ u, (fun p => T u p) =ᵐ[μ] fun p => scalarFirstJetProductLower r (a p) (u p) := by
  let F := scalarFirstJetProductLowerFamily r
  have hm : Measurable (fun p => F (a p)) := F.continuous.measurable.comp ha
  have hnorm (p : P) : ‖F (a p)‖ ≤ ‖F‖*D :=
    (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb p) (norm_nonneg F))
  exact bounded_real_operator_L2_multiplier μ (fun p => F (a p)) hm.aestronglyMeasurable
    (‖F‖*D) (mul_nonneg (norm_nonneg F) hD) hnorm

#print axioms scalarFirstJetProductLowerFamily
#print axioms actual_bounded_first_jet_lower_L2_operator
run_cmd Lean.logInfo "AGY30:ACTUAL_BOUNDED_FIRST_JET_LOWER_L2_OPERATOR_NOT_PASS"
end FirstJetLowerCoefficientFamily

section OriginalReferenceWeightedGradientAssembly

set_option maxHeartbeats 600000 in
/-- Assemble the original reference weighted gradient from its actual weight
coefficients. Their global bound is kept explicit for the body/end estimates;
no scalar Laplacian, Fredholm inverse or target-Y membership is assumed here. -/
theorem original_reference_weighted_gradient_from_actual_weight_coefficients :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E),
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A)
      (hμ : ASDGeometry.MetricVolumeCondition G g μ)
      (φ : ASDGeometry.Complement G → ℝ),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ → (∀ p, φ p ≠ 0) →
    let a := fun p i => (NormedSpace.fromTangentSpace (𝕜 := ℝ) (φ p))
      ((mfderiv (𝓡 4) 𝓘(ℝ,ℝ) φ p) (CovariantSobolev.metricFrame g p i));
      Measurable a →
      (∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ (∀ p, ‖φ p‖ ≤ C) ∧ ∀ p, ‖a p‖ ≤ B) →
    ∀ (k : ℕ) (hk : 1 ≤ k)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (enc : X ≃ₜ ASDDomains.Sobolev E J atlas g μ A D 0 k)
      (read : X → ASDAdjoint.CovariantTensor E 0),
      (∀ x, ASDDomains.PhysicalRealization E J atlas g μ A D 0 k φ (enc x) (read x)) →
      (∀ x y (c : ℝ), read (x+c•y) = read x+c•read y) →
    ∃ N : X →L[ℝ] Lp (CovariantSobolev.JetValue (n := 4)
        (r := ASDDomains.coefficientDimension) 0 1) 2 μ,
      ∀ t : ASDDomains.OrbifoldCore E J atlas g μ A D 0 k,
        (fun p => N (enc.symm (ASDDomains.ofCore E J atlas g μ A D 0 k t)) p) =ᵐ[μ]
          CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
            (fun _ => 1) (fun q => φ q • t.val.val q) 1 := by
  intro K disk G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro ν omega atlas g μ A D hμ φ hφ hφnz a ha hbd k hk X _ _ enc read hPhys hlin
  obtain ⟨C,B,hC,hB,hCb,hBb⟩ := hbd
  obtain ⟨F,hFi,hFval,hFrange,hFclosed⟩ := original_carrier_full_jet_clm E J atlas g μ A D hμ
    0 k φ hφnz X enc read hPhys hlin
  let j0 : Fin (k+1) := 0
  let j1 : Fin (k+1) := ⟨1,Nat.lt_succ_of_le hk⟩
  let Z0 := originalJetComponent μ F j0
  let Z1 := originalJetComponent μ F j1
  obtain ⟨M,hMnorm,hMval⟩ := bounded_real_scalar_L2_multiplier μ (F :=
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 1)
    φ hφ.continuous.measurable C hC hCb
  obtain ⟨R,hRnorm,hRval⟩ := actual_bounded_first_jet_lower_L2_operator μ
    ASDDomains.coefficientDimension a ha B hB hBb
  let N := M.comp Z1 + R.comp Z0
  refine ⟨N,?_⟩
  intro t
  let x := enc.symm (ASDDomains.ofCore E J atlas g μ A D 0 k t)
  have hcore (j : Fin (k+1)) :
      (fun p => originalJetComponent μ F j x p) =ᵐ[μ]
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
          (fun _ => 1) t.val.val j.val := by
    have he : originalJetComponent μ F j x = (t.val.property.2 j).toLp
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
          (fun _ => 1) t.val.val j.val) := by
      rw [originalJetComponent_value,hFval]
      change (enc (enc.symm _)).val j = _
      rw [enc.apply_symm_apply]
      rfl
    exact he.symm ▸ (t.val.property.2 j).coeFn_toLp
  filter_upwards [hMval (Z1 x),hRval (Z0 x),hcore j0,hcore j1,
    Lp.coeFn_add (M (Z1 x)) (R (Z0 x))] with p hm hr h0 h1 hadd
  change (M (Z1 x)+R (Z0 x)) p = _
  change (M (Z1 x)+R (Z0 x)) p = M (Z1 x) p+R (Z0 x) p at hadd
  calc
    _ = M (Z1 x) p+R (Z0 x) p := hadd
    _ = φ p • Z1 x p+scalarFirstJetProductLower ASDDomains.coefficientDimension (a p) (Z0 x p) :=
      congrArg₂ (fun u v => u+v) hm hr
    _ = φ p • CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
        ASDDomains.coefficientBasis (fun _ => 1) t.val.val 1 p +
      scalarFirstJetProductLower ASDDomains.coefficientDimension (a p)
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val
          ASDDomains.coefficientBasis (fun _ => 1) t.val.val 0 p) :=
      congrArg₂ (fun u v => φ p • u+
        scalarFirstJetProductLower ASDDomains.coefficientDimension (a p) v) h1 h0
    _ = _ := (actual_scalar_weight_first_jet_coefficient_identity E J g A D φ hφ
      t.val.val t.val.property.1 p).symm

#print axioms original_reference_weighted_gradient_from_actual_weight_coefficients
run_cmd Lean.logInfo "AGY30:ACTUAL_REFERENCE_WEIGHTED_GRADIENT_FROM_SAME_WEIGHT_COEFFICIENTS_NOT_PASS"
end OriginalReferenceWeightedGradientAssembly

section ActualPreferredFrameBorelValues
universe w z

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The actual preferred coordinates, rather than only their norm, are Borel
when the same preferred-to-fixed transitions are Borel. -/
theorem actual_preferred_bundle_coordinates_measurable
    {P : Type u} {H : Type v} {F : Type w} {V : P → Type z}
    [TopologicalSpace P] [TopologicalSpace H] [ChartedSpace H P] [SecondCountableTopology P]
    [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    [SecondCountableTopology (F →L[ℝ] F)]
    [∀ p, NormedAddCommGroup (V p)] [∀ p, NormedSpace ℝ (V p)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    (s : ∀ p, V p) (hs : Continuous (fun p => (⟨p,s p⟩ : TotalSpace F V)))
    (hframe : ∀ a : P,
      @Measurable P (F →L[ℝ] F) ‹MeasurableSpace P› (borel (F →L[ℝ] F))
        (fun q => ((trivializationAt F V q).continuousLinearMapAt ℝ q).comp
          ((trivializationAt F V a).symmL ℝ q))) :
    @Measurable P F ‹MeasurableSpace P› (borel F)
      (fun q => (trivializationAt F V q).continuousLinearMapAt ℝ q (s q)) := by
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  letI : MeasurableSpace (F →L[ℝ] F) := borel (F →L[ℝ] F)
  letI : BorelSpace (F →L[ℝ] F) := ⟨rfl⟩
  let U := CountableChartCover.patches (H := H) (F := F) (V := V)
  let f := fun q => (trivializationAt F V q).continuousLinearMapAt ℝ q (s q)
  have hcover : ∀ q, ∃ n, q ∈ U n := CountableChartCover.patches_cover
  have hU : ∀ n, MeasurableSet (U n) := CountableChartCover.patches_measurable
  have hlocal (n : ℕ) : CountableBorelPatch.LocalMeasurable (U n) f := by
    change Measurable (fun q : U n => f q.val)
    cases hc : CountableChartCover.centers (H := H) (F := F) (V := V) n with
    | none =>
      intro B hB
      have he : (fun q : U n => f q.val) ⁻¹' B = ∅ := by
        ext q
        have hq := q.property
        simp [U,CountableChartCover.patches,hc] at hq
      rw [he]
      exact MeasurableSet.empty
    | some a =>
      let e := trivializationAt F V a
      have hbase (q : U n) : q.val ∈ e.baseSet := by
        have hq := q.property
        have hq' : q.val ∈ (chartAt H a).source ∩ e.baseSet := by
          simpa only [U,CountableChartCover.patches,hc,CountableChartCover.neighborhood] using hq
        exact hq'.2
      have hfixed : Continuous (fun q : U n => e.continuousLinearMapAt ℝ q.val (s q.val)) := by
        have he : (fun q : U n => e.continuousLinearMapAt ℝ q.val (s q.val)) =
            (fun q : U n => (e (⟨q.val,s q.val⟩ : TotalSpace F V)).2) := by
          funext q
          exact e.continuousLinearMapAt_apply_of_mem ℝ (hbase q) (s q.val)
        rw [he]
        exact (e.continuousOn.comp_continuous (hs.comp continuous_subtype_val)
          (fun q => e.mem_source.mpr (hbase q))).snd
      have hop : Measurable (fun q : U n =>
          ((trivializationAt F V q.val).continuousLinearMapAt ℝ q.val).comp
            (e.symmL ℝ q.val)) := (hframe a).comp measurable_subtype_coe
      have hm : Measurable (fun q : U n =>
          (((trivializationAt F V q.val).continuousLinearMapAt ℝ q.val).comp
            (e.symmL ℝ q.val)) (e.continuousLinearMapAt ℝ q.val (s q.val))) :=
        (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F) (F := F)).continuous.measurable.comp
          (hop.prodMk hfixed.measurable)
      have he : (fun q : U n => f q.val) =
          (fun q : U n => (((trivializationAt F V q.val).continuousLinearMapAt ℝ q.val).comp
            (e.symmL ℝ q.val)) (e.continuousLinearMapAt ℝ q.val (s q.val))) := by
        funext q
        dsimp only [ContinuousLinearMap.comp_apply]
        rw [e.symmL_continuousLinearMapAt (hbase q)]
      rw [he]
      exact hm
  have hm := CountableBorelPatch.patch_measurable U hcover hU (fun _ => f) hlocal
  exact hm

#print axioms actual_preferred_bundle_coordinates_measurable
run_cmd Lean.logInfo "AGY30:SAME_PREFERRED_FRAME_ACTUAL_COORDINATES_BOREL_NOT_PASS"
end ActualPreferredFrameBorelValues

section OriginalScalarPreferredBorelReadout
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_scalar_preferred_coordinates_measurable
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    (∀ a : ASDGeometry.Complement G,
      @Measurable (ASDGeometry.Complement G) (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
        (borel _) (borel _)
        (fun q => ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      @Measurable (ASDGeometry.Complement G) ASDAdjoint.AdjointModel (borel _) (borel _)
        (fun q => CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel
          (V := ASDAdjoint.Fiber E) q (T q 0)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro hframe T hT
  have hs := original_smooth_scalar_tensor_section E J T hT
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
    (fun q => (⟨q,T q 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) at hs
  have hm := actual_preferred_bundle_coordinates_measurable (H := Model 4)
    (fun q => T q 0) hs.continuous hframe
  have he : (fun q => CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber E) q (T q 0)) =
      (fun q => (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q (T q 0)) := by
    funext q
    exact congrFun ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).coe_continuousLinearEquivAt_eq
      (R := ℝ) (mem_baseSet_trivializationAt _ _ q)) (T q 0)
  rw [he]
  exact hm

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The exact original scalar metric readout is Borel. Its preferred frame
is preserved; only the new geometric transition input is used. -/
theorem original_scalar_metric_readout_measurable
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    (∀ a : ASDGeometry.Complement G,
      @Measurable (ASDGeometry.Complement G) (ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
        (borel _) (borel _)
        (fun q => ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) q).continuousLinearMapAt ℝ q).comp
            ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).symmL ℝ q))) →
    ∀ (g : ASDGeometry.Metric G) (T : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      @Measurable (ASDGeometry.Complement G)
        (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0)
        (borel _) (borel _) (CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
          ASDDomains.coefficientBasis (fun _ => 1) T) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  letI : MeasurableSpace ASDAdjoint.AdjointModel := borel _
  letI : BorelSpace ASDAdjoint.AdjointModel := ⟨rfl⟩
  letI : MeasurableSpace (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 0) := borel _
  letI : BorelSpace (CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 0) := ⟨rfl⟩
  let b := ASDDomains.coefficientBasis
  intro hframe g T hT
  have hc := original_scalar_preferred_coordinates_measurable E J hframe T hT
  have hj (j : Fin ASDDomains.coefficientDimension) : Measurable (fun q =>
      b.repr (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) q (T q 0)) j) :=
    ((b.coord j).toContinuousLinearMap.continuous.measurable).comp hc
  let val : ASDGeometry.Complement G → CovariantSobolev.JetValue (n := 4)
      (r := ASDDomains.coefficientDimension) 0 0 := fun q => WithLp.toLp 2
    fun idx : (Fin 0 → Fin 4) × Fin ASDDomains.coefficientDimension =>
    ∑ j, CFC.sqrt (Matrix.gram ℝ b) idx.2 j *
      b.repr (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel
        (V := ASDAdjoint.Fiber E) q (T q 0)) j
  have hm : @Measurable (ASDGeometry.Complement G)
      (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0)
      (borel _) (borel _) val :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_lambda fun idx => Finset.measurable_sum _ fun j hj' => (hj j).const_mul _)
  have he : CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g b (fun _ => 1) T = val := by
    funext q
    apply PiLp.ext
    intro idx
    change 1 * (∑ j, CFC.sqrt (CovariantSobolev.fiberGram ASDAdjoint.AdjointModel
      (V := ASDAdjoint.Fiber E) b q) idx.2 j *
      b.repr (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q
        (T q (fun i => CovariantSobolev.metricFrame g q (idx.1 i)))) j) = _
    rw [one_mul,AdjointUnitaryFrame.fiberGram_eq_modelGram E J _ b q]
    have hv : (fun i : Fin 0 => CovariantSobolev.metricFrame g q (idx.1 i)) = 0 :=
      Subsingleton.elim _ _
    rw [hv]
  rw [he]
  exact hm

#print axioms original_scalar_preferred_coordinates_measurable
#print axioms original_scalar_metric_readout_measurable
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_SCALAR_METRIC_COEFFICIENT_ACTUAL_BOREL_VALUE_NOT_PASS"
end OriginalScalarPreferredBorelReadout

section IntrinsicScalarMetricTrace
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {W : Type v} [AddCommGroup W] [Module ℝ W]

set_option maxHeartbeats 300000 in
/-- The scalar trace uses the same bilinear tensor in any actual orthonormal
frame. This transports the native trace to smooth local body frames. -/
theorem bilinear_trace_independent_of_orthonormal_basis {n : ℕ}
    (T : MultilinearMap ℝ (fun _ : Fin 2 => E) W)
    (e f : OrthonormalBasis (Fin n) ℝ E) :
    (∑ i : Fin n, T ![e i,e i]) = ∑ j : Fin n, T ![f j,f j] := by
  classical
  let R : Matrix (Fin n) (Fin n) ℝ := fun j i => inner ℝ (f j) (e i)
  have hR : R*R.transpose = 1 := by
    ext j k
    change (∑ i : Fin n, inner ℝ (f j) (e i)*inner ℝ (f k) (e i)) =
      if j = k then 1 else 0
    have hs : (∑ i : Fin n, inner ℝ (f j) (e i)*inner ℝ (f k) (e i)) =
        inner ℝ (f j) (f k) := by
      calc
        _ = ∑ i : Fin n, inner ℝ (f j) (e i)*inner ℝ (e i) (f k) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [real_inner_comm (f k) (e i)]
        _ = _ := e.sum_inner_mul_inner (f j) (f k)
    exact hs.trans (orthonormal_iff_ite.mp f.orthonormal j k)
  have he (i : Fin n) : (∑ j : Fin n, R j i • f j) = e i := f.sum_repr' (e i)
  have hh := bilinear_diagonal_frame_change T (fun j => f j) R
  simp_rw [he] at hh
  rw [hR] at hh
  simpa [Matrix.one_apply] using hh

#print axioms bilinear_trace_independent_of_orthonormal_basis
run_cmd Lean.logInfo "AGY30:SAME_SCALAR_NATIVE_TRACE_INDEPENDENT_OF_ORTHONORMAL_FRAME_NOT_PASS"
end IntrinsicScalarMetricTrace

section OriginalScalarTraceInSmoothLocalFrames
open PhysicalTangentMetric
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 600000 in
/-- The literal preferred-frame scalar trace is the trace in the actual smooth
local metric frame on the same chart, for exactly the same native tensor. -/
theorem original_metric_trace_equals_smooth_local_frame
    (g : SmoothMetric (n := n) M) (a q : M) (hq : q ∈ (extChartAt (𝓡 n) a).source)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 n) q) W) :
    (∑ i : Fin n, T ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]) =
      ∑ i : Fin n, T ![LocalMetricFrame.frameField g a i q,LocalMetricFrame.frameField g a i q] := by
  classical
  let e := CFCMetricReadout.originalMetricONB g q
  let f : Fin n → PhysicalTangent g q := fun i =>
    (PhysicalTangent.toNative g q).symm (LocalMetricFrame.frameField g a i q)
  have hf : Orthonormal ℝ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    change g.tensor q (LocalMetricFrame.frameField g a i q)
      (LocalMetricFrame.frameField g a j q) = _
    exact LocalMetricFrame.frameField_pair g a q hq i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) :=
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank'
      (PhysicalTensorReadout.physical_finrank g q).symm).ge
  let b : OrthonormalBasis (Fin n) ℝ (PhysicalTangent g q) := OrthonormalBasis.mk hf hsp
  have heV (i : Fin n) : (e i).val = CovariantSobolev.metricFrame g q i := by
    change (CFCMetricReadout.originalMetricONB g q i).val = _
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i]
    rfl
  have hbV (i : Fin n) : (b i).val = LocalMetricFrame.frameField g a i q := by
    simp only [b,OrthonormalBasis.coe_mk]
    rfl
  let P := PhysicalTangent.physicalTensor g q T
  have hl (i : Fin n) : P ![e i,e i] =
      T ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i] := by
    change T (fun j : Fin 2 => (![e i,e i] j).val) = _
    apply congrArg T
    funext j
    fin_cases j <;> exact heV i
  have hr (i : Fin n) : P ![b i,b i] =
      T ![LocalMetricFrame.frameField g a i q,LocalMetricFrame.frameField g a i q] := by
    change T (fun j : Fin 2 => (![b i,b i] j).val) = _
    apply congrArg T
    funext j
    fin_cases j <;> exact hbV i
  calc
    _ = ∑ i : Fin n, P ![e i,e i] := Finset.sum_congr rfl (fun i hi => (hl i).symm)
    _ = ∑ i : Fin n, P ![b i,b i] :=
      bilinear_trace_independent_of_orthonormal_basis P.toMultilinearMap e b
    _ = _ := Finset.sum_congr rfl (fun i hi => hr i)

#print axioms original_metric_trace_equals_smooth_local_frame
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_SCALAR_TRACE_EQUALS_SMOOTH_BODY_FRAME_NOT_PASS"
end OriginalScalarTraceInSmoothLocalFrames

section OriginalScalarNativeDeltaSmoothness

set_option maxHeartbeats 300000 in
theorem original_scalar_smooth_tensor_of_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ T : ASDAdjoint.CovariantTensor E 0,
      ASDAdjoint.SmoothSection E J (fun p => T p 0) →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hs
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
    (fun p => (⟨p,T p 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) at hs
  apply (AdjointTensorEvaluation.originalSmoothTensor_iff_local_evaluations E J T).mpr
  intro U hU Y hY
  have he : (fun p => (⟨p,T p (fun j => Y j p)⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) =
      (fun p => (⟨p,T p 0⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) := by
    funext p
    exact congrArg (fun v => (⟨p,T p v⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
      (Subsingleton.elim _ _)
  rw [he]
  exact hs.contMDiffOn

set_option maxHeartbeats 600000 in
/-- The exact native scalar Laplacian core is a smooth section on the same
bundle. Trace invariance moves the preferred formula to smooth local frames. -/
theorem original_scalar_native_delta_core_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (c : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel c →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel (scalarNativeDeltaCore E J g A D c) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D c hc
  let T : ASDAdjoint.CovariantTensor E 2 := AdjointHigherCovariantJets.smoothJetTensor E J g A D c hc 2
  have hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D c hc 2
  apply original_scalar_smooth_tensor_of_section E J (scalarNativeDeltaCore E J g A D c)
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
    (fun p => (⟨p,scalarNativeDeltaCore E J g A D c p 0⟩ :
      TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
  intro q
  let U := (extChartAt (𝓡 4) q).source
  have hU : IsOpen U := by
    simpa only [U,extChartAt_source] using (chartAt (Model 4) q).open_source
  have hq : q ∈ U := mem_extChartAt_source (I := 𝓡 4) q
  have hv (p : ASDGeometry.Complement G) (hp : p ∈ U) :
      scalarNativeDeltaCore E J g A D c p 0 =
        -(∑ i : Fin 4, T p ![LocalMetricFrame.frameField g q i p,LocalMetricFrame.frameField g q i p]) := by
    change -(∑ j : Fin 4, ∑ k : Fin 4, (CovariantSobolev.metricGram g p)⁻¹ j k •
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 p
        ![CovariantSobolev.tangentFrame p j,CovariantSobolev.tangentFrame p k]) = _
    apply congrArg Neg.neg
    calc
      _ = ∑ i : Fin 4, CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 p
          ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i] :=
        (original_scalar_second_jet_trace E J g A D c hc p).symm
      _ = ∑ i : Fin 4, T p ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i] := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D c hc 2 p) _).symm
      _ = _ := original_metric_trace_equals_smooth_local_frame g q p hp (T p)
  have hi (i : Fin 4) :
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
        (fun p => (⟨p,T p ![LocalMetricFrame.frameField g q i p,LocalMetricFrame.frameField g q i p]⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U := by
    have hh := AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT U hU
      (fun _ : Fin 2 => LocalMetricFrame.frameField g q i)
      (fun _ => LocalMetricFrame.frameField_contMDiffOn g q i)
    have he : (fun p => (⟨p,T p (fun _ : Fin 2 => LocalMetricFrame.frameField g q i p)⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) =
        (fun p => (⟨p,T p ![LocalMetricFrame.frameField g q i p,LocalMetricFrame.frameField g q i p]⟩ :
          TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) := by
      funext p
      apply congrArg (fun v => (⟨p,T p v⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)))
      funext j
      fin_cases j <;> rfl
    rw [← he]
    exact hh
  have hsum : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun p => (⟨p,∑ i : Fin 4, T p ![LocalMetricFrame.frameField g q i p,LocalMetricFrame.frameField g q i p]⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U := by
    apply ContMDiffOn.sum_section
    intro i hi'
    exact hi i
  have hdelta : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun p => (⟨p,scalarNativeDeltaCore E J g A D c p 0⟩ :
        TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U :=
    hsum.neg_section.congr (fun p hp => congrArg
      (fun v => (⟨p,v⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) (hv p hp))
  exact hdelta.contMDiffAt (hU.mem_nhds hq)

#print axioms original_scalar_smooth_tensor_of_section
#print axioms original_scalar_native_delta_core_smooth
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_NATIVE_SCALAR_DELTA_CORE_SMOOTHNESS_NOT_PASS"
end OriginalScalarNativeDeltaSmoothness

section ActualOrbifoldScalarLiftDerivative

set_option maxHeartbeats 300000 in
/-- The actual zero-tensor cover lift reads the same actual adjoint section,
including its full-axis smoothness and original isotropy values. -/
theorem original_orbifold_scalar_tensor_to_section
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
    (T : ASDAdjoint.CovariantTensor E 0)
    (hT : ASDAdjoint.OrbifoldSmoothTensorInChart E C 0 T) :
    ASDAdjoint.OrbifoldSmoothInChart E C (fun p => T p 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  obtain ⟨f,hf,hread,hdeck⟩ := hT
  let ev := (continuousMultilinearCurryFin0 ℝ (Model 4) ASDAdjoint.AdjointModel).toContinuousLinearEquiv.toContinuousLinearMap
  let g := fun z : Model 4 => f z 0
  have hg : ContDiffOn ℝ ∞ g (ASDGeometry.uniformizingSource G ν C.chart) :=
    ev.contDiff.comp_contDiffOn hf
  refine ⟨g,hg,?_,?_⟩
  · intro z
    have hh := hread z (0 : Fin 0 → Model 4)
    have he : (fun i : Fin 0 => ASDAdjoint.coverTangent ν C.chart z ((0 : Fin 0 → Model 4) i)) = 0 :=
      Subsingleton.elim _ _
    simpa only [g,he] using hh
  · intro k z hz
    have hh := hdeck k z hz (0 : Fin 0 → Model 4)
    have he : (fun i : Fin 0 => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z
        ((0 : Fin 0 → Model 4) i)) = 0 := Subsingleton.elim _ _
    simpa only [g,he] using hh

set_option maxHeartbeats 300000 in
/-- The original native adjoint derivative pulls back to the derivative of
the same full-axis scalar lift plus the actual supplied cover connection. -/
theorem actual_cover_connection_on_scalar_lift
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition E C J A D B →
    ∀ (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (f : Model 4 → ASDAdjoint.AdjointModel),
      (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart,
        f z.val = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z))) →
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Model 4),
      C.fiberIsometry z (D.val T (ASDAdjoint.coverPoint ν C.chart z)
        (ASDAdjoint.coverTangent ν C.chart z v)) = fderiv ℝ f z.val v+B z.val v (f z.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C B hB T hT f hread z v
  have he : EqOn (ASDAdjoint.localLift E C T) f (ASDAdjoint.OffAxisSource (G := G) ν C.chart) := by
    intro x hx
    simp only [ASDAdjoint.localLift,dif_pos hx]
    exact (hread ⟨x,hx⟩).symm
  have hd : fderivWithin ℝ (ASDAdjoint.localLift E C T)
      (ASDAdjoint.OffAxisSource (G := G) ν C.chart) z.val = fderiv ℝ f z.val :=
    (fderivWithin_congr' he z.property).trans (fderivWithin_of_isOpen C.offAxis_open z.property)
  have hz : ASDAdjoint.localLift E C T z.val = f z.val := he z.property
  calc
    _ = fderivWithin ℝ (ASDAdjoint.localLift E C T)
        (ASDAdjoint.OffAxisSource (G := G) ν C.chart) z.val v+
      B z.val v (ASDAdjoint.localLift E C T z.val) := (hB.2.2 T hT z v).symm
    _ = _ := by rw [hd,hz]

#print axioms original_orbifold_scalar_tensor_to_section
#print axioms actual_cover_connection_on_scalar_lift
run_cmd Lean.logInfo "AGY30:SAME_FULL_AXIS_SCALAR_LIFT_ACTUAL_NATIVE_CONNECTION_DERIVATIVE_NOT_PASS"
end ActualOrbifoldScalarLiftDerivative

section ActualScalarFirstJetFullAxisLift

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- A smooth scalar cover lift and the same actual cover connection give a
smooth full-axis lift of the literal first covariant jet.  This statement
records the values; the tensor deck law is a separate obligation. -/
theorem actual_scalar_first_jet_full_axis_lift
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition E C J A D B →
    ∀ (T : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
      ASDAdjoint.OrbifoldSmoothTensorInChart E C 0 T →
    ∃ F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel,
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource G ν C.chart) ∧
      ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 1 → Model 4),
        F z.val v = C.fiberIsometry z
          (CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val T 1
            (ASDAdjoint.coverPoint ν C.chart z)
            (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C B hB T hT horb
  obtain ⟨f,hf,hread,hdeck⟩ := original_orbifold_scalar_tensor_to_section E C T horb
  let L : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel :=
    fun z => fderiv ℝ f z+(B z).flip (f z)
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ f) (ASDGeometry.uniformizingSource G ν C.chart) :=
    hf.fderiv_of_isOpen C.uniformizing_open (by simp)
  have hlow : ContDiffOn ℝ ∞ (fun z => (B z).flip (f z))
      (ASDGeometry.uniformizingSource G ν C.chart) := by
    apply contDiffOn_clm_apply.mpr
    intro v
    exact (hB.1.clm_apply contDiffOn_const).clm_apply hf
  have hL : ContDiffOn ℝ ∞ L (ASDGeometry.uniformizingSource G ν C.chart) :=
    hdf.add hlow
  let uncurry := (continuousMultilinearCurryFin1 ℝ (Model 4)
    ASDAdjoint.AdjointModel).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun z => uncurry (L z),uncurry.contDiff.comp_contDiffOn hL,?_⟩
  intro z v
  change fderiv ℝ f z.val (v 0)+B z.val (v 0) (f z.val) = _
  rw [actual_scalar_first_jet_is_native_derivative E J g A D]
  exact (actual_cover_connection_on_scalar_lift E J A D C B hB
    (fun p => T p 0) (original_smooth_scalar_tensor_section E J T hT) f hread z (v 0)).symm

#print axioms actual_scalar_first_jet_full_axis_lift
run_cmd Lean.logInfo "AGY30:SAME_FIRST_JET_FULL_AXIS_SMOOTH_LIFT_VALUES_DECK_PENDING_NOT_PASS"
end ActualScalarFirstJetFullAxisLift

section ActualOffAxisCoverDensity

set_option maxHeartbeats 300000 in
theorem original_normal_projection_zero_iff (z : Model 4) :
    ASDGeometry.normalProjection z = 0 ↔ z 2 = 0 ∧ z 3 = 0 := by
  have h (i : Fin 2) : ASDGeometry.normalProjection z i = if i = 0 then z 2 else z 3 := by
    fin_cases i <;> simp [ASDGeometry.normalProjection,EuclideanSpace.basisFun_inner,
      EuclideanSpace.inner_single_left]
  constructor
  · intro hz
    constructor
    · simpa [h] using congrArg (fun x : Model 2 => x 0) hz
    · simpa [h] using congrArg (fun x : Model 2 => x 1) hz
  · rintro ⟨h2,h3⟩
    ext i
    simp [h,h2,h3]

set_option maxHeartbeats 300000 in
theorem original_uniformizing_normal_axis_iff (ν : ℕ) (z : Model 4) :
    (ASDGeometry.normalUniformizingCoordinates ν z 2 = 0 ∧
      ASDGeometry.normalUniformizingCoordinates ν z 3 = 0) ↔ ASDGeometry.normalProjection z = 0 := by
  have hp : ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates ν z) =
      KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap ν (ASDGeometry.normalProjection z) := by
    ext i
    fin_cases i <;> simp [ASDGeometry.normalProjection,ASDGeometry.normalInclusion,
      ASDGeometry.tangentialProjection,ASDGeometry.normalUniformizingCoordinates,EuclideanSpace.basisFun_inner,
      EuclideanSpace.inner_single_left]
  rw [← original_normal_projection_zero_iff,hp]
  calc
    _ ↔ ‖KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap ν
        (ASDGeometry.normalProjection z)‖ = 0 := norm_eq_zero.symm
    _ ↔ ‖ASDGeometry.normalProjection z‖ = 0 := by
      rw [KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone.coverMap_norm]
    _ ↔ _ := norm_eq_zero

set_option maxHeartbeats 300000 in
theorem original_off_axis_source_eq
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    ASDAdjoint.OffAxisSource (G := G) ν C =
      ASDGeometry.uniformizingSource G ν C ∩ {z | ASDGeometry.normalProjection z ≠ 0} := by
  ext z
  by_cases hz : z ∈ ASDGeometry.uniformizingSource G ν C
  · change (z ∈ ASDGeometry.uniformizingSource G ν C ∧
        C.chart (ASDGeometry.normalUniformizingCoordinates ν z) ∉ range (Completion.surfaceMap disk)) ↔ _
    rw [C.surface_iff _ hz,original_uniformizing_normal_axis_iff]
    rfl
  · simp [ASDAdjoint.OffAxisSource,hz]

set_option maxHeartbeats 300000 in
/-- The genuine punctured cover is dense in the entire original open
uniformizing source, including its singular axis. -/
theorem original_off_axis_cover_dense
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    ASDGeometry.uniformizingSource G ν C ⊆ closure (ASDAdjoint.OffAxisSource (G := G) ν C) := by
  let M := LinearMap.ker ASDGeometry.normalProjection.toLinearMap
  have hproper : M ≠ ⊤ := by
    intro he
    have hh : ASDGeometry.normalProjection (EuclideanSpace.basisFun (Fin 4) ℝ 2) = 0 := by
      change EuclideanSpace.basisFun (Fin 4) ℝ 2 ∈ M
      rw [he]
      trivial
    have hh' := (original_normal_projection_zero_iff _).mp hh
    simpa using hh'.1
  have hinterior : interior (M : Set (Model 4)) = ∅ := by
    by_contra hn
    exact hproper (M.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr hn))
  have hd : Dense {z : Model 4 | ASDGeometry.normalProjection z ≠ 0} := by
    have he : (M : Set (Model 4))ᶜ = {z : Model 4 | ASDGeometry.normalProjection z ≠ 0} := by
      ext z
      rfl
    rw [← he]
    exact interior_eq_empty_iff_dense_compl.mp hinterior
  intro z hz
  rw [original_off_axis_source_eq]
  exact (ASDGeometry.uniformizingSource_isOpen G ν C).inter_closure ⟨hz,hd z⟩

#print axioms original_off_axis_cover_dense
run_cmd Lean.logInfo "AGY30:ORIGINAL_FULL_AXIS_SOURCE_PUNCTURED_COVER_DENSITY_NOT_PASS"
end ActualOffAxisCoverDensity

section ActualFullAxisLiftUniqueness

def originalDeckLinear (ν : ℕ) (k : ℤ) : Model 4 →L[ℝ] Model 4 :=
  ASDGeometry.tangentialProjection+ASDGeometry.normalInclusion.comp
    ((KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover.normalRotation
      (ASDAdjoint.deckCircle ν k)).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ASDGeometry.normalProjection)

theorem original_deck_coordinates_fderiv (ν : ℕ) (k : ℤ) (z : Model 4) :
    fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z = originalDeckLinear ν k :=
  (originalDeckLinear ν k).hasFDerivAt.fderiv

set_option maxHeartbeats 300000 in
/-- Full-axis representatives with the same actual off-axis values are
unique on the entire original uniformizing source. -/
theorem original_full_axis_lift_unique
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G)
    {W : Type v} [TopologicalSpace W] [T2Space W]
    {f g : Model 4 → W}
    (hf : ContinuousOn f (ASDGeometry.uniformizingSource G ν C))
    (hg : ContinuousOn g (ASDGeometry.uniformizingSource G ν C))
    (he : EqOn f g (ASDAdjoint.OffAxisSource (G := G) ν C)) :
    EqOn f g (ASDGeometry.uniformizingSource G ν C) :=
  he.of_subset_closure hf hg (fun _ hz => hz.1) (original_off_axis_cover_dense ν C)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- Any continuous actual tensor lift satisfies its full-axis deck law
as soon as that law is known for its genuine off-axis values. -/
theorem original_tensor_cover_deck_law_of_off_axis
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
    (d : ℕ)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin d => Model 4) ASDAdjoint.AdjointModel)
    (hF : ContinuousOn F (ASDGeometry.uniformizingSource G ν C.chart))
    (hoff : ∀ (k : ℤ) (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
      (v : Fin d → Model 4),
      F (ASDAdjoint.deckCoordinates ν k z.val)
        (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z.val (v i)) =
          C.isotropy k (F z.val v)) :
    ∀ (k : ℤ) (z : Model 4), z ∈ ASDGeometry.uniformizingSource G ν C.chart →
      ∀ v : Fin d → Model 4,
        F (ASDAdjoint.deckCoordinates ν k z)
          (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z (v i)) =
            C.isotropy k (F z v) := by
  intro k z hz v
  rw [original_deck_coordinates_fderiv]
  let dk := originalDeckLinear ν k
  have hc : ContinuousOn (fun z => F (ASDAdjoint.deckCoordinates ν k z))
      (ASDGeometry.uniformizingSource G ν C.chart) :=
    hF.comp dk.continuous.continuousOn (fun x hx => C.deck_source k x hx)
  have hl : ContinuousOn (fun z => F (ASDAdjoint.deckCoordinates ν k z) (fun i => dk (v i)))
      (ASDGeometry.uniformizingSource G ν C.chart) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Model 4) ASDAdjoint.AdjointModel
      (fun i => dk (v i))).continuous.comp_continuousOn hc
  have hr : ContinuousOn (fun z => C.isotropy k (F z v))
      (ASDGeometry.uniformizingSource G ν C.chart) :=
    (C.isotropy k).continuous.comp_continuousOn
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin d => Model 4)
        ASDAdjoint.AdjointModel v).continuous.comp_continuousOn hF)
  apply original_full_axis_lift_unique ν C.chart hl hr ?_ hz
  intro x hx
  simpa only [original_deck_coordinates_fderiv] using hoff k ⟨x,hx⟩ v

#print axioms original_full_axis_lift_unique
#print axioms original_tensor_cover_deck_law_of_off_axis
run_cmd Lean.logInfo "AGY30:ACTUAL_FULL_AXIS_LIFT_UNIQUENESS_AND_DECK_EXTENSION_NOT_PASS"
end ActualFullAxisLiftUniqueness

section ActualCoverDifferentialDeck

set_option maxHeartbeats 600000 in
/-- The actual ambient cover differential respects the same deck map.
Both target base points coincide by the original chart's deck_base law. -/
theorem original_uniformizing_differential_deck
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (k : ℤ) (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Model 4),
      ASDGeometry.uniformizingDerivative G ν C.chart (ASDAdjoint.deckCoordinates ν k z.val)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDAdjoint.deckCoordinates ν k z.val)).symm
          (fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z.val v)) =
      ASDGeometry.uniformizingDerivative G ν C.chart z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro k z v
  have hwU := C.deck_source k z.val z.property.1
  have hwOff : ASDAdjoint.deckCoordinates ν k z.val ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart :=
    ⟨hwU,by rw [C.deck_base k z.val z.property.1]; exact z.property.2⟩
  have hwn : ASDGeometry.normalProjection (ASDAdjoint.deckCoordinates ν k z.val) ≠ 0 := by
    exact ((Set.ext_iff.mp (original_off_axis_source_eq ν C.chart)
      (ASDAdjoint.deckCoordinates ν k z.val)).mp hwOff).2
  have hUw := (ASDGeometry.uniformizingMap_contMDiffAt G ν C.chart hwU hwn).mdifferentiableAt (by simp)
  have hdk : MDifferentiableAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4)
      (ASDAdjoint.deckCoordinates ν k) z.val :=
    (originalDeckLinear ν k).differentiableAt.mdifferentiableAt
  have hcomp := mfderiv_comp z.val hUw hdk
  have he : ASDGeometry.uniformizingMap G ν C.chart ∘ ASDAdjoint.deckCoordinates ν k =ᶠ[𝓝 z.val]
      ASDGeometry.uniformizingMap G ν C.chart := by
    filter_upwards [C.uniformizing_open.mem_nhds z.property.1] with x hx
    exact C.deck_base k x hx
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓡 4)
  rw [hcomp] at hd
  have hv := congrArg (fun L => L v) hd
  simp only [ContinuousLinearMap.comp_apply,mfderiv_eq_fderiv] at hv
  have hfrom (x a : Model 4) : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm a = a := rfl
  have hto (x a : Model 4) : NormedSpace.fromTangentSpace (𝕜 := ℝ) x a = a := rfl
  simpa [ASDGeometry.uniformizingDerivative,hfrom,hto,tangentSpaceCast] using hv

#print axioms original_uniformizing_differential_deck
run_cmd Lean.logInfo "AGY30:ORIGINAL_ACTUAL_COVER_DIFFERENTIAL_DECK_NATURALITY_NOT_PASS"
end ActualCoverDifferentialDeck

section ActualNativeTensorLiftDeck

set_option maxHeartbeats 600000 in
theorem original_cover_tangent_deck
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (k : ℤ) (z w : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
      (hw : w.val = ASDAdjoint.deckCoordinates ν k z.val)
      (hbase : ASDAdjoint.coverPoint ν C.chart w = ASDAdjoint.coverPoint ν C.chart z)
      (v : Model 4),
      ASDAdjoint.coverTangent ν C.chart w (fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z.val v) =
        ASDAdjoint.coverTangent ν C.chart z v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro k z w hw hbase v
  have hinc (a : Model 4) :
      ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint ν C.chart w) a =
      ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint ν C.chart z) a :=
    congrArg (fun p : ASDGeometry.Complement G =>
      (show Model 4 from ASDGeometry.inclusionDerivativeInverse G p a)) hbase
  unfold ASDAdjoint.coverTangent
  simp only [ContinuousLinearMap.comp_apply]
  rw [hinc]
  apply congrArg (ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint ν C.chart z))
  change ASDGeometry.uniformizingDerivative G ν C.chart w.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm
        (fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z.val v)) =
    ASDGeometry.uniformizingDerivative G ν C.chart z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
  rw [hw]
  exact original_uniformizing_differential_deck E C k z v

set_option maxHeartbeats 300000 in
theorem original_native_tensor_base_transport
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (d : ℕ)
    (T : ASDAdjoint.CovariantTensor E d)
    {p q : ASDGeometry.Complement G} (hpq : p = q)
    (a : Fin d → TangentSpace (𝓡 4) p) (b : Fin d → TangentSpace (𝓡 4) q)
    (hab : ∀ i, @Eq (Model 4) (a i) (b i)) :
    T p a = hpq.symm ▸ T q b := by
  subst q
  have he : a = b := funext hab
  rw [he]

set_option maxHeartbeats 600000 in
/-- The off-axis deck law follows from the original native tensor and the
actual cover differential and fiber laws.  It is not extra lift data. -/
theorem original_native_tensor_lift_off_axis_deck
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
    (d : ℕ) (T : ASDAdjoint.CovariantTensor E d)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin d => Model 4) ASDAdjoint.AdjointModel)
    (hread : ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin d → Model 4),
      F z.val v = C.fiberIsometry z
        (T (ASDAdjoint.coverPoint ν C.chart z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) :
    ∀ (k : ℤ) (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin d → Model 4),
      F (ASDAdjoint.deckCoordinates ν k z.val)
        (fun i => fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z.val (v i)) =
          C.isotropy k (F z.val v) := by
  intro k z v
  let w : ASDAdjoint.OffAxisSource (G := G) ν C.chart :=
    ⟨ASDAdjoint.deckCoordinates ν k z.val,C.deck_source k z.val z.property.1,
      by rw [C.deck_base k z.val z.property.1]; exact z.property.2⟩
  have hbase : ASDAdjoint.coverPoint ν C.chart w = ASDAdjoint.coverPoint ν C.chart z :=
    Subtype.ext (C.deck_base k z.val z.property.1)
  have ht := original_native_tensor_base_transport E d T hbase
    (fun i => ASDAdjoint.coverTangent ν C.chart w
      (fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z.val (v i)))
    (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))
    (fun i => original_cover_tangent_deck E C k z w rfl hbase (v i))
  calc
    _ = C.fiberIsometry w (T (ASDAdjoint.coverPoint ν C.chart w)
        (fun i => ASDAdjoint.coverTangent ν C.chart w
          (fderiv ℝ (ASDAdjoint.deckCoordinates ν k) z.val (v i)))) := hread w _
    _ = C.fiberIsometry w (hbase.symm ▸ T (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i))) := congrArg (C.fiberIsometry w) ht
    _ = C.isotropy k (C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
        (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) :=
      C.deck_fibers k z w rfl hbase _
    _ = _ := by rw [hread z v]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_smooth_native_tensor_lift_is_orbifold
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
    (d : ℕ) (T : ASDAdjoint.CovariantTensor E d)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin d => Model 4) ASDAdjoint.AdjointModel)
    (hF : ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource G ν C.chart))
    (hread : ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin d → Model 4),
      F z.val v = C.fiberIsometry z
        (T (ASDAdjoint.coverPoint ν C.chart z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) :
    ASDAdjoint.OrbifoldSmoothTensorInChart E C d T :=
  ⟨F,hF,hread,original_tensor_cover_deck_law_of_off_axis E C d F hF.continuousOn
    (original_native_tensor_lift_off_axis_deck E C d T F hread)⟩

#print axioms original_cover_tangent_deck
#print axioms original_smooth_native_tensor_lift_is_orbifold
run_cmd Lean.logInfo "AGY30:SAME_NATIVE_TENSOR_LIFT_DERIVES_FULL_AXIS_DECK_LAW_NOT_PASS"
end ActualNativeTensorLiftDeck

section OriginalScalarFirstJetOrbifold

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The actual smooth native first derivative of an original scalar core
has the full original orbifold tensor lift, including every deck slot. -/
theorem original_scalar_first_covariant_jet_orbifold
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition E C J A D B →
    ∀ (T : ASDAdjoint.CovariantTensor E 0)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      ASDAdjoint.OrbifoldSmoothTensorInChart E C 0 T →
      ASDAdjoint.OrbifoldSmoothTensorInChart E C 1
        (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT 1) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C B hB T hT horb
  obtain ⟨F,hF,hread⟩ := actual_scalar_first_jet_full_axis_lift E J g A D C B hB T hT horb
  apply original_smooth_native_tensor_lift_is_orbifold E C 1 _ F hF
  intro z v
  rw [hread z v]
  exact congrArg (C.fiberIsometry z)
    (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT 1
      (ASDAdjoint.coverPoint ν C.chart z)) _).symm

#print axioms original_scalar_first_covariant_jet_orbifold
run_cmd Lean.logInfo "AGY30:ORIGINAL_SCALAR_NATIVE_FIRST_DERIVATIVE_FULL_ORBIFOLD_TENSOR_NOT_PASS"
end OriginalScalarFirstJetOrbifold

section OriginalScalarCoreGradient

set_option maxHeartbeats 300000 in
/-- The zeroth metric coefficient of the actual first derivative is
exactly the first metric coefficient of the original scalar core. -/
theorem original_scalar_gradient_zero_jet_coefficient
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (T : ASDAdjoint.CovariantTensor E 0)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT 1) 0 =
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis
        (fun _ => 1) T 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT
  funext q
  apply WithLp.ofLp_injective 2
  funext idx
  have hzero (v : Fin 1 → TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val
        (AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT 1) 0 q v =
      AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT 1 q v := by
    simp only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,FiberBundle.extend_apply_self]
  simp only [CovariantSobolev.weightedJet,WithLp.ofLp_toLp,hzero]
  rw [congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT 1 q) _]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The actual reference gradient of an original scalar core lies in the
same original one-form core at order zero.  Its finite norm is the supplied
first jet, and its orbifold property is proved from the actual connection. -/
theorem original_scalar_core_gradient_is_original_one_form_core
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
    ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
      (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
      (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A),
      (∀ s, ∃ B, ASDAdjoint.CoverConnectionCondition E (atlas.charts s) J A D B) →
    ∀ (k : ℕ), 1 ≤ k → ∀ a : ASDDomains.OrbifoldCore E J atlas g μ A D 0 k,
      ∃ b : ASDDomains.OrbifoldCore E J atlas g μ A D 1 0,
        b.val.val = AdjointHigherCovariantJets.smoothJetTensor E J g A D
          a.val.val a.val.property.1 1 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ A D hcover k hk a
  let T := AdjointHigherCovariantJets.smoothJetTensor E J g A D a.val.val a.val.property.1 1
  have hT := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D
    a.val.val a.val.property.1 1
  have horb : ASDAdjoint.OrbifoldSmoothTensor E atlas 1 T := by
    intro s
    obtain ⟨B,hB⟩ := hcover s
    exact original_scalar_first_covariant_jet_orbifold E J g A D (atlas.charts s) B hB
      a.val.val a.val.property.1 (a.property s)
  refine ⟨⟨⟨T,hT,?_⟩,horb⟩,rfl⟩
  intro j
  have hj : j = 0 := Fin.ext (by have h := j.isLt; omega)
  subst j
  have he := original_scalar_gradient_zero_jet_coefficient E J g A D a.val.val a.val.property.1
  exact (congrArg (fun f => MemLp f 2 μ) he).mpr (a.val.property.2 ⟨1,by omega⟩)

#print axioms original_scalar_gradient_zero_jet_coefficient
#print axioms original_scalar_core_gradient_is_original_one_form_core
run_cmd Lean.logInfo "AGY30:ORIGINAL_SCALAR_CORE_ACTUAL_REFERENCE_GRADIENT_ORIGINAL_ONE_FORM_CORE_NOT_PASS"
end OriginalScalarCoreGradient

section ActualNormalCoverMetricForms
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

theorem original_normal_projection_coordinates (z : Model 4) :
    ASDGeometry.normalProjection z = WithLp.toLp 2 ![z 2,z 3] := by
  ext i
  fin_cases i <;> simp [ASDGeometry.normalProjection,EuclideanSpace.inner_single_left]

theorem original_normal_radius_eq_norm (z : Model 4) :
    ASDGeometry.normalRadius z = ‖ASDGeometry.normalProjection z‖ := by
  simp [ASDGeometry.normalRadius,EuclideanSpace.norm_eq,Fin.sum_univ_succ,
    original_normal_projection_coordinates,Real.norm_eq_abs,sq_abs]

set_option maxHeartbeats 300000 in
/-- The original four-dimensional radial formula is the actual normal
radial covector, with the same unchanged radius. -/
theorem original_radial_coefficient_eq_normal_form (z u : Model 4) :
    ASDGeometry.radialCoefficient z u =
      radialForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) := by
  simp [ASDGeometry.radialCoefficient,original_normal_radius_eq_norm,
    radialForm_apply,radialUnit,inner_smul_left,inner_coordinates,
    original_normal_projection_coordinates,div_eq_mul_inv]
  ring

set_option maxHeartbeats 300000 in
/-- The original four-dimensional angular coefficient is exactly dtheta
of the actual punctured normal coordinate. -/
theorem original_angular_coefficient_eq_normal_theta (z u : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.angularCoefficient z u =
      thetaForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) := by
  have hden : (z 2)^2+(z 3)^2 = ‖ASDGeometry.normalProjection z‖^2 := by
    simp [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,original_normal_projection_coordinates]
  rw [thetaForm_eq hz]
  simp only [ASDGeometry.angularCoefficient,hden,ContinuousLinearMap.smul_apply,smul_eq_mul,
    angularForm_apply,angularUnit,inner_smul_left,RCLike.conj_to_real]
  rw [inner_coordinates]
  simp [quarterTurn_apply,original_normal_projection_coordinates,div_eq_mul_inv,inv_pow,pow_two]
  <;> ring

#print axioms original_radial_coefficient_eq_normal_form
#print axioms original_angular_coefficient_eq_normal_theta
run_cmd Lean.logInfo "AGY30:SAME_RADIUS_ORIGINAL_CONE_RADIAL_AND_ANGULAR_COVECTORS_NOT_PASS"
end ActualNormalCoverMetricForms

section ActualNormalCoverDifferentialCoordinates
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

set_option maxHeartbeats 300000 in
/-- The differential of the original radius-preserving four-dimensional
cover is assembled from its unchanged tangential part and actual normal
cover differential. -/
theorem original_normal_uniformizing_fderiv (ν : ℕ) (z : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z =
      ASDGeometry.tangentialProjection+ASDGeometry.normalInclusion.comp
        ((fderiv ℝ (coverMap ν) (ASDGeometry.normalProjection z)).comp ASDGeometry.normalProjection) := by
  have hc := ((coverMap_contDiffAt ν hz).differentiableAt (by simp)).hasFDerivAt.comp z
    ASDGeometry.normalProjection.hasFDerivAt
  exact (ASDGeometry.tangentialProjection.hasFDerivAt.add
    (ASDGeometry.normalInclusion.hasFDerivAt.comp z hc)).fderiv

set_option maxHeartbeats 300000 in
theorem original_normal_uniformizing_base_and_normal (ν : ℕ) (z : Model 4) :
    ASDGeometry.baseCoordinates (ASDGeometry.normalUniformizingCoordinates ν z) = ASDGeometry.baseCoordinates z ∧
    ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates ν z) =
      coverMap ν (ASDGeometry.normalProjection z) := by
  constructor
  · ext i
    fin_cases i <;> simp [ASDGeometry.baseCoordinates,ASDGeometry.normalUniformizingCoordinates,
      ASDGeometry.tangentialProjection,ASDGeometry.normalInclusion,EuclideanSpace.inner_single_left]
  · ext i
    fin_cases i <;> simp [ASDGeometry.normalProjection,ASDGeometry.normalUniformizingCoordinates,
      ASDGeometry.tangentialProjection,ASDGeometry.normalInclusion,EuclideanSpace.inner_single_left]

set_option maxHeartbeats 300000 in
theorem original_normal_uniformizing_differential_base_and_normal (ν : ℕ) (z u : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.baseCoordinates (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z u) =
      ASDGeometry.baseCoordinates u ∧
    ASDGeometry.normalProjection (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z u) =
      fderiv ℝ (coverMap ν) (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u) := by
  rw [original_normal_uniformizing_fderiv ν z hz]
  constructor
  · ext i
    fin_cases i <;> simp [ASDGeometry.baseCoordinates,ASDGeometry.tangentialProjection,
      ASDGeometry.normalInclusion,EuclideanSpace.inner_single_left]
  · ext i
    fin_cases i <;> simp [ASDGeometry.normalProjection,ASDGeometry.tangentialProjection,
      ASDGeometry.normalInclusion,EuclideanSpace.inner_single_left]

#print axioms original_normal_uniformizing_fderiv
run_cmd Lean.logInfo "AGY30:SAME_RADIUS_PRESERVING_NORMAL_COVER_ACTUAL_DIFFERENTIAL_COORDINATES_NOT_PASS"
end ActualNormalCoverDifferentialCoordinates

section ActualConeTensorCoverPullback
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

set_option maxHeartbeats 600000 in
/-- The original cone tensor separates into its actual surface metric,
the actual normal cone metric, and the specified normal connection terms. -/
theorem original_cone_tensor_normal_decomposition
    (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.coneTensor ν b a z u v =
      b.tensor (ASDGeometry.baseCoordinates z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
          (ASDGeometry.baseCoordinates u))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
          (ASDGeometry.baseCoordinates v))+
      metric (ν : ℝ) (ASDGeometry.normalProjection z)
        (ASDGeometry.normalProjection u) (ASDGeometry.normalProjection v)+
      ‖ASDGeometry.normalProjection z‖^2/(ν : ℝ)^2 *
        (thetaForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u)*
            a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v)+
          a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u)*
            thetaForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection v)+
          a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u)*
            a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v)) := by
  have hc (w : Model 4) :
      coneAngularForm (ν : ℝ) (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection w) =
      (‖ASDGeometry.normalProjection z‖/(ν : ℝ))*
        thetaForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection w) := by
    rw [coneAngularForm_eq_thetaForm hz]
    rfl
  unfold ASDGeometry.coneTensor
  rw [original_radial_coefficient_eq_normal_form,original_radial_coefficient_eq_normal_form,
    original_angular_coefficient_eq_normal_theta _ _ hz,
    original_angular_coefficient_eq_normal_theta _ _ hz,original_normal_radius_eq_norm]
  unfold metric
  rw [hc u,hc v]
  ring

set_option maxHeartbeats 600000 in
/-- Pullback through the same genuine radius-preserving integer-angle
map. The normal metric becomes Euclidean, and dtheta keeps its exact ν. -/
theorem original_cone_tensor_actual_cover_pullback
    {ν : ℕ} (hν : ν ≠ 0) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.coneTensor ν b a (ASDGeometry.normalUniformizingCoordinates ν z)
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z u)
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z v) =
      b.tensor (ASDGeometry.baseCoordinates z)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
          (ASDGeometry.baseCoordinates u))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
          (ASDGeometry.baseCoordinates v))+
      inner ℝ (ASDGeometry.normalProjection u) (ASDGeometry.normalProjection v)+
      ‖ASDGeometry.normalProjection z‖^2/(ν : ℝ)^2 *
        (((ν : ℝ)*thetaForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection u))*
            a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v)+
          a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u)*
            ((ν : ℝ)*thetaForm (ASDGeometry.normalProjection z) (ASDGeometry.normalProjection v))+
          a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u)*
            a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v)) := by
  have hp := original_normal_uniformizing_base_and_normal ν z
  have hu := original_normal_uniformizing_differential_base_and_normal ν z u hz
  have hv := original_normal_uniformizing_differential_base_and_normal ν z v hz
  have hn : ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates ν z) ≠ 0 := by
    rw [hp.2]
    exact coverMap_ne_zero ν hz
  rw [original_cone_tensor_normal_decomposition _ _ _ _ _ _ hn]
  rw [hp.1,hp.2,hu.1,hu.2,hv.1,hv.2,coverMap_metric_pullback hν hz,coverMap_norm,
    coverMap_thetaForm ν hz,coverMap_thetaForm ν hz]

#print axioms original_cone_tensor_actual_cover_pullback
run_cmd Lean.logInfo "AGY30:ORIGINAL_CONE_METRIC_ACTUAL_COVER_PULLBACK_AND_ANGULAR_SCALE_NOT_PASS"
end ActualConeTensorCoverPullback

section ActualFullAxisConePairing
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

/-- The unchanged normal coordinate after the actual smooth connection
shear.  The formula is defined at the axis without polar denominators. -/
def originalCoverNormalShear (ν : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z u : Model 4) : Model 2 :=
  ASDGeometry.normalProjection u+
    ((ν : ℝ)⁻¹*a (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates u)) •
      quarterTurn (ASDGeometry.normalProjection z)

def originalFullAxisConePairing (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) : ℝ :=
  b.tensor (ASDGeometry.baseCoordinates z)
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
      (ASDGeometry.baseCoordinates u))
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
      (ASDGeometry.baseCoordinates v))+
  inner ℝ (originalCoverNormalShear ν a z u) (originalCoverNormalShear ν a z v)

set_option maxHeartbeats 300000 in
theorem actual_normal_theta_quarter_turn {z : Model 2} (hz : z ≠ 0) (u : Model 2) :
    thetaForm z u = (‖z‖^2)⁻¹*inner ℝ (quarterTurn z) u := by
  rw [thetaForm_eq hz]
  simp [angularForm_apply,angularUnit,inner_smul_left,inv_pow,pow_two,mul_assoc]

set_option maxHeartbeats 600000 in
/-- The full original cone pullback is exactly the nonsingular connection
shear pairing, retaining the original surface metric and normal connection. -/
theorem original_cone_cover_equals_full_axis_pairing
    {ν : ℕ} (hν : ν ≠ 0) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4)
    (hz : ASDGeometry.normalProjection z ≠ 0) :
    ASDGeometry.coneTensor ν b a (ASDGeometry.normalUniformizingCoordinates ν z)
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z u)
      (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z v) =
      originalFullAxisConePairing ν b a z u v := by
  rw [original_cone_tensor_actual_cover_pullback hν b a z u v hz]
  rw [actual_normal_theta_quarter_turn hz,actual_normal_theta_quarter_turn hz]
  unfold originalFullAxisConePairing originalCoverNormalShear
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,RCLike.conj_to_real]
  rw [real_inner_comm (ASDGeometry.normalProjection u) (quarterTurn (ASDGeometry.normalProjection z)),
    quarterTurn_inner,real_inner_self_eq_norm_sq]
  have hn := norm_ne_zero_iff.mpr hz
  have hnr : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
  field_simp [hn,hnr]
  <;> ring

set_option maxHeartbeats 300000 in
theorem original_base_coordinates_contDiff : ContDiff ℝ ∞ ASDGeometry.baseCoordinates := by
  let B : Model 4 →L[ℝ] Model 2 :=
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 0)).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℝ 0)+
      (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 1)).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have he : (fun z => B z) = ASDGeometry.baseCoordinates := by
    funext z
    simp [B,ASDGeometry.baseCoordinates,EuclideanSpace.inner_single_left]
  rw [← he]
  exact B.contDiff

set_option maxHeartbeats 300000 in
theorem original_cover_normal_shear_smooth (ν : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (ha : ContDiff ℝ ∞ a) (u : Model 4) :
    ContDiff ℝ ∞ (fun z => originalCoverNormalShear ν a z u) := by
  exact contDiff_const.add
    ((contDiff_const.mul ((ha.comp original_base_coordinates_contDiff).clm_apply contDiff_const)).smul
      (quarterTurn.contDiff.comp ASDGeometry.normalProjection.contDiff))

#print axioms original_cone_cover_equals_full_axis_pairing
#print axioms original_cover_normal_shear_smooth
run_cmd Lean.logInfo "AGY30:ORIGINAL_CONE_COVER_NONSINGULAR_CONNECTION_SHEAR_NOT_PASS"
end ActualFullAxisConePairing

section ActualFullAxisConePairingRegularity
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

set_option maxHeartbeats 300000 in
theorem original_model_surface_metric_pairing_smooth
    (b : SmoothMetric (n := 2) (Model 2)) (u v : Model 2) :
    ContDiff ℝ ∞ (fun z : Model 2 => b.tensor z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) := by
  have hfield (w : Model 2) : ContMDiffOn (𝓡 2) (𝓡 2).tangent ∞
      (fun z : Model 2 => (⟨z,(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w⟩ :
        TangentBundle (𝓡 2) (Model 2))) univ := by
    intro z hz
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const).contMDiffWithinAt
  have h := LeviCivitaSmooth.metric_pairing_contMDiffOn b univ isOpen_univ
    (fun z => (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
    (fun z => (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) (hfield u) (hfield v)
  exact (contMDiffOn_univ.mp h).contDiff

set_option maxHeartbeats 300000 in
theorem original_full_axis_cone_pairing_smooth
    (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) (u v : Model 4) :
    ContDiff ℝ ∞ (fun z => originalFullAxisConePairing ν b a z u v) := by
  exact ((original_model_surface_metric_pairing_smooth b
    (ASDGeometry.baseCoordinates u) (ASDGeometry.baseCoordinates v)).comp
    original_base_coordinates_contDiff).add
      ((original_cover_normal_shear_smooth ν a ha u).inner ℝ
        (original_cover_normal_shear_smooth ν a ha v))

set_option maxHeartbeats 300000 in
theorem original_full_axis_cone_pairing_symmetric
    (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u v : Model 4) :
    originalFullAxisConePairing ν b a z u v = originalFullAxisConePairing ν b a z v u := by
  unfold originalFullAxisConePairing
  rw [b.symmetric,real_inner_comm]

set_option maxHeartbeats 600000 in
/-- The actual full-axis extension is positive definite even on the axis.
The connection shear cannot destroy the surface-plus-normal splitting. -/
theorem original_full_axis_cone_pairing_positive
    (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) (hu : u ≠ 0) :
    0 < originalFullAxisConePairing ν b a z u u := by
  by_cases hb : ASDGeometry.baseCoordinates u = 0
  · have hn : ASDGeometry.normalProjection u ≠ 0 := by
      intro hn
      apply hu
      have hN := (original_normal_projection_zero_iff u).mp hn
      have h0 : u 0 = 0 := by
        simpa [ASDGeometry.baseCoordinates] using congrArg (fun x : Model 2 => x 0) hb
      have h1 : u 1 = 0 := by
        simpa [ASDGeometry.baseCoordinates] using congrArg (fun x : Model 2 => x 1) hb
      ext i
      fin_cases i <;> simp [h0,h1,hN.1,hN.2]
    have hs : originalCoverNormalShear ν a z u = ASDGeometry.normalProjection u := by
      simp [originalCoverNormalShear,hb]
    have hi := (real_inner_self_pos.mpr hn)
    simpa [originalFullAxisConePairing,hb,hs] using hi
  · have hbu : (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm
        (ASDGeometry.baseCoordinates u) ≠ 0 := by
      intro he
      apply hb
      have hv := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)) he
      simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero] using hv
    exact add_pos_of_pos_of_nonneg (b.positive _ _ hbu) (real_inner_self_nonneg)

#print axioms original_full_axis_cone_pairing_smooth
#print axioms original_full_axis_cone_pairing_positive
run_cmd Lean.logInfo "AGY30:ACTUAL_FULL_AXIS_CONE_PAIRING_SMOOTH_SYMMETRIC_POSITIVE_NOT_PASS"
end ActualFullAxisConePairingRegularity

section ActualFullAxisCoverMetric
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

def originalBaseLinear : Model 4 →L[ℝ] Model 2 :=
  (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 0)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)+
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ 1)).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

theorem original_base_linear_value (z : Model 4) :
    originalBaseLinear z = ASDGeometry.baseCoordinates z := by
  simp [originalBaseLinear,ASDGeometry.baseCoordinates,EuclideanSpace.inner_single_left]

def originalCoverNormalShearLinear (ν : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ)
    (z : Model 4) : Model 4 →L[ℝ] Model 2 :=
  ASDGeometry.normalProjection+
    ((a (ASDGeometry.baseCoordinates z)).comp originalBaseLinear).smulRight
      ((ν : ℝ)⁻¹ • quarterTurn (ASDGeometry.normalProjection z))

theorem original_cover_normal_shear_linear_value
    (ν : ℕ) (a : Model 2 → Model 2 →L[ℝ] ℝ) (z u : Model 4) :
    originalCoverNormalShearLinear ν a z u = originalCoverNormalShear ν a z u := by
  simp [originalCoverNormalShearLinear,originalCoverNormalShear,
    original_base_linear_value,smul_smul,mul_comm]

/-- The same full-axis cone pairing as a genuine native tangent tensor. -/
def originalFullAxisCoverTensor (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4) :
    TangentSpace (𝓡 4) z →L[ℝ] TangentSpace (𝓡 4) z →L[ℝ] ℝ :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 4) z) :=
    FiniteDimensional.of_injective (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toLinearMap
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).injective
  let B := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ASDGeometry.baseCoordinates z)).symm.toContinuousLinearMap.comp
    (originalBaseLinear.comp (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap)
  let N := (originalCoverNormalShearLinear ν a z).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).toContinuousLinearMap
  let body : TangentSpace (𝓡 4) z →L[ℝ] TangentSpace (𝓡 4) z →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap {
      toFun u := (b.tensor (ASDGeometry.baseCoordinates z) (B u)).comp B
      map_add' u v := by
        ext w
        change b.tensor _ (B (u+v)) (B w) = b.tensor _ (B u) (B w)+b.tensor _ (B v) (B w)
        simp only [map_add,ContinuousLinearMap.add_apply]
      map_smul' c u := by
        ext v
        change b.tensor _ (B (c • u)) (B v) = c • b.tensor _ (B u) (B v)
        simp only [map_smul,ContinuousLinearMap.smul_apply,RingHom.id_apply] }
  let normal : TangentSpace (𝓡 4) z →L[ℝ] TangentSpace (𝓡 4) z →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap {
      toFun u := (innerSL ℝ (N u)).comp N
      map_add' u v := by
        ext w
        change inner ℝ (N (u+v)) (N w) = inner ℝ (N u) (N w)+inner ℝ (N v) (N w)
        rw [map_add,inner_add_left]
      map_smul' c u := by
        ext v
        change inner ℝ (N (c • u)) (N v) = c • inner ℝ (N u) (N v)
        simp only [map_smul,inner_smul_left,RCLike.conj_to_real,smul_eq_mul] }
  body+normal

set_option maxHeartbeats 300000 in
theorem original_full_axis_cover_tensor_value
    (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (z : Model 4)
    (u v : TangentSpace (𝓡 4) z) :
    originalFullAxisCoverTensor ν b a z u v = originalFullAxisConePairing ν b a z
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z) v) := by
  simp [originalFullAxisCoverTensor,ContinuousLinearMap.bilinearComp_apply,
    originalFullAxisConePairing,original_base_linear_value,original_cover_normal_shear_linear_value]

set_option maxHeartbeats 600000 in
/-- A genuine SmoothMetric on the full unchanged four-dimensional cover,
including the axis, built from the actual cone surface metric and connection. -/
def originalFullAxisCoverMetric (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (a : Model 2 → Model 2 →L[ℝ] ℝ) (ha : ContDiff ℝ ∞ a) :
    SmoothMetric (n := 4) (Model 4) where
  tensor := originalFullAxisCoverTensor ν b a
  symmetric := by
    intro z u v
    rw [original_full_axis_cover_tensor_value,original_full_axis_cover_tensor_value]
    exact original_full_axis_cone_pairing_symmetric ν b a _ _ _
  positive := by
    intro z u hu
    rw [original_full_axis_cover_tensor_value]
    apply original_full_axis_cone_pairing_positive
    intro he
    apply hu
    exact (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).injective (he.trans (map_zero _).symm)
  coefficients_smooth := by
    intro q i j
    have he : (fun z : Model 4 => originalFullAxisCoverTensor ν b a
        ((extChartAt (𝓡 4) q).symm z) (chartFrame q z i) (chartFrame q z j)) =
        (fun z => originalFullAxisConePairing ν b a z
          (EuclideanSpace.basisFun (Fin 4) ℝ i) (EuclideanSpace.basisFun (Fin 4) ℝ j)) := by
      funext z
      rw [original_full_axis_cover_tensor_value]
      simp [chartFrame,extChartAt_model_space_eq_id,mfderiv_id]
    rw [he]
    exact (original_full_axis_cone_pairing_smooth ν b a ha _ _).contDiffOn

#print axioms originalFullAxisCoverMetric
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_FULL_AXIS_COVER_GENUINE_SMOOTH_METRIC_NOT_PASS"
end ActualFullAxisCoverMetric

section ActualNativeMetricNormalCover

theorem original_model_tangent_to (n : ℕ) (x v : Model n) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) x v = v := rfl

theorem original_model_tangent_from (n : ℕ) (x v : Model n) :
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v = v := rfl

set_option maxHeartbeats 600000 in
/-- Chain rule for the literal normal chart after the actual cover.
This is the ambient differential used by the original native coverTangent. -/
theorem original_uniformizing_differential_normal_chart
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C) (v : Model 4),
      ASDGeometry.uniformizingDerivative G ν C z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
      mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart (ASDGeometry.normalUniformizingCoordinates ν z.val)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (ASDGeometry.normalUniformizingCoordinates ν z.val)).symm
          (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z.val v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z v
  have hn : ASDGeometry.normalProjection z.val ≠ 0 :=
    ((Set.ext_iff.mp (original_off_axis_source_eq ν C) z.val).mp z.property).2
  have hc := (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds z.property.1)).mdifferentiableAt (by simp)
  have hu := ((ASDGeometry.normalUniformizingCoordinates_contDiffAt ν hn).differentiableAt
    (by simp)).mdifferentiableAt
  have hd := congrArg (fun L => L v) (mfderiv_comp z.val hc hu)
  simp only [ContinuousLinearMap.comp_apply,mfderiv_eq_fderiv] at hd
  simpa [ASDGeometry.uniformizingDerivative,ASDGeometry.uniformizingMap,
    original_model_tangent_to,original_model_tangent_from] using hd

set_option maxHeartbeats 600000 in
theorem original_cover_tangent_normal_chart
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C)
      (hn : ¬ (ASDGeometry.normalUniformizingCoordinates ν z.val 2 = 0 ∧
        ASDGeometry.normalUniformizingCoordinates ν z.val 3 = 0)) (v : Model 4),
      ASDAdjoint.coverTangent ν C z v =
      ASDGeometry.normalChartVector G C (ASDGeometry.normalUniformizingCoordinates ν z.val)
        z.property.1 hn (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z.val v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z hn v
  exact congrArg (ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint ν C z))
    (original_uniformizing_differential_normal_chart G ν C z v)

set_option maxHeartbeats 600000 in
/-- The original normal form supplies a genuine smooth full-axis cover
metric with exactly the same native off-axis tensor values. -/
theorem same_original_normal_cover_has_smooth_metric
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ s : Completion.Surface disk, ∃ gc : SmoothMetric (n := 4) (Model 4),
      ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s)) (u v : Model 4),
        D.metric.tensor (ASDAdjoint.coverPoint ν (D.normalCharts s) z)
          (ASDAdjoint.coverTangent ν (D.normalCharts s) z u)
          (ASDAdjoint.coverTangent ν (D.normalCharts s) z v) =
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro s
  let gc := originalFullAxisCoverMetric ν (D.surfaceMetrics s) (D.normalConnections s) (hD.2.1.2.1 s)
  refine ⟨gc,?_⟩
  intro z u v
  have hn : ASDGeometry.normalProjection z.val ≠ 0 :=
    ((Set.ext_iff.mp (original_off_axis_source_eq ν (D.normalCharts s)) z.val).mp z.property).2
  have hnc : ¬ (ASDGeometry.normalUniformizingCoordinates ν z.val 2 = 0 ∧
      ASDGeometry.normalUniformizingCoordinates ν z.val 3 = 0) := by
    rwa [original_uniformizing_normal_axis_iff]
  calc
    _ = ASDGeometry.coneTensor ν (D.surfaceMetrics s) (D.normalConnections s)
        (ASDGeometry.normalUniformizingCoordinates ν z.val)
        (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z.val u)
        (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z.val v) := by
      rw [original_cover_tangent_normal_chart G ν (D.normalCharts s) z hnc u,
        original_cover_tangent_normal_chart G ν (D.normalCharts s) z hnc v]
      exact hD.2.1.2.2 s _ z.property.1 hnc _ _
    _ = originalFullAxisConePairing ν (D.surfaceMetrics s) (D.normalConnections s) z.val u v :=
      original_cone_cover_equals_full_axis_pairing (Nat.ne_of_gt hD.1) _ _ z.val u v hn
    _ = _ := by
      change _ = originalFullAxisCoverTensor ν (D.surfaceMetrics s) (D.normalConnections s) z.val _ _
      rw [original_full_axis_cover_tensor_value,ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]

#print axioms same_original_normal_cover_has_smooth_metric
run_cmd Lean.logInfo "AGY30:ORIGINAL_NATIVE_METRIC_HAS_SAME_FULL_AXIS_SMOOTH_COVER_METRIC_NOT_PASS"
end ActualNativeMetricNormalCover

section ActualNormalCoverTangentEquivalence

set_option maxHeartbeats 600000 in
/-- Nondegeneracy of the actual native covering differential follows
from the proved same-metric pullback, rather than an assumed cover inverse. -/
theorem same_original_normal_cover_tangent_injective
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s)),
      Function.Injective (ASDAdjoint.coverTangent ν (D.normalCharts s) z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro s z u v huv
  obtain ⟨gc,hgc⟩ := same_original_normal_cover_has_smooth_metric G ν D hD s
  have hzero : ASDAdjoint.coverTangent ν (D.normalCharts s) z (u-v) = 0 := by
    rw [map_sub,huv,sub_self]
  have hu : u-v = 0 := by
    by_contra hn
    have hnonzero : (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm (u-v) ≠ 0 := by
      intro he
      apply hn
      have hh := congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val) he
      simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero] using hh
    have hp := gc.positive z.val _ hnonzero
    have he := hgc z (u-v) (u-v)
    rw [hzero,map_zero] at he
    linarith
  exact sub_eq_zero.mp hu

set_option maxHeartbeats 600000 in
/-- The same genuine coverTangent is a continuous linear equivalence on
the punctured source. No replacement tangent map is chosen. -/
theorem same_original_normal_cover_tangent_equiv
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (D : ASDGeometry.MetricData G)
    (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := G) ν (D.normalCharts s)),
      ∃ e : Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν (D.normalCharts s) z),
        ∀ v, e v = ASDAdjoint.coverTangent ν (D.normalCharts s) z v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro s z
  let T := TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν (D.normalCharts s) z)
  let e0 := tangentSpaceCastModel (𝓡 4) (ASDAdjoint.coverPoint ν (D.normalCharts s) z)
  letI : FiniteDimensional ℝ T := FiniteDimensional.of_injective e0.toLinearMap e0.injective
  let L := ASDAdjoint.coverTangent ν (D.normalCharts s) z
  have hi : Function.Injective L := same_original_normal_cover_tangent_injective G ν D hD s z
  have hdim : Module.finrank ℝ (Model 4) = Module.finrank ℝ T := e0.toLinearEquiv.finrank_eq.symm
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  exact ⟨e,fun _ => rfl⟩

#print axioms same_original_normal_cover_tangent_equiv
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_NATIVE_COVER_TANGENT_GENUINE_EQUIVALENCE_NOT_PASS"
end ActualNormalCoverTangentEquivalence

section ActualNormalUniformizingLocalInverse
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone

set_option maxHeartbeats 300000 in
theorem original_base_and_normal_joint_injective {u v : Model 4}
    (hb : ASDGeometry.baseCoordinates u = ASDGeometry.baseCoordinates v)
    (hn : ASDGeometry.normalProjection u = ASDGeometry.normalProjection v) : u = v := by
  ext i
  fin_cases i
  · simpa [ASDGeometry.baseCoordinates] using congrArg (fun x : Model 2 => x 0) hb
  · simpa [ASDGeometry.baseCoordinates] using congrArg (fun x : Model 2 => x 1) hb
  · simpa [original_normal_projection_coordinates] using congrArg (fun x : Model 2 => x 0) hn
  · simpa [original_normal_projection_coordinates] using congrArg (fun x : Model 2 => x 1) hn

set_option maxHeartbeats 600000 in
theorem original_normal_uniformizing_fderiv_injective {ν : ℕ} (hν : ν ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    Function.Injective (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z) := by
  intro u v huv
  have hu := original_normal_uniformizing_differential_base_and_normal ν z u hz
  have hv := original_normal_uniformizing_differential_base_and_normal ν z v hz
  have hb := congrArg ASDGeometry.baseCoordinates huv
  rw [hu.1,hv.1] at hb
  have hn := congrArg ASDGeometry.normalProjection huv
  rw [hu.2,hv.2] at hn
  exact original_base_and_normal_joint_injective hb (coverMap_fderiv_injective hν hz hn)

set_option maxHeartbeats 600000 in
theorem original_normal_uniformizing_invertible_derivative {ν : ℕ} (hν : ν ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    ∃ e : Model 4 ≃L[ℝ] Model 4,
      HasFDerivAt (ASDGeometry.normalUniformizingCoordinates ν) e.toContinuousLinearMap z := by
  let L := fderiv ℝ (ASDGeometry.normalUniformizingCoordinates ν) z
  have hi : Function.Injective L := original_normal_uniformizing_fderiv_injective hν z hz
  have hs : Function.Surjective L := LinearMap.injective_iff_surjective.mp hi
  let e := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  exact ⟨e,((ASDGeometry.normalUniformizingCoordinates_contDiffAt ν hz).differentiableAt
    (by simp)).hasFDerivAt⟩

set_option maxHeartbeats 600000 in
/-- The actual radius-preserving cover has a smooth local inverse at
every genuine off-axis point.  Both inverse equations come from an actual
OpenPartialHomeomorph, not from a replacement cover. -/
theorem original_normal_uniformizing_smooth_local_inverse {ν : ℕ} (hν : ν ≠ 0)
    (z : Model 4) (hz : ASDGeometry.normalProjection z ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Model 4) (Model 4),
      z ∈ e.source ∧ (∀ x, e x = ASDGeometry.normalUniformizingCoordinates ν x) ∧
      ContDiffAt ℝ ∞ e.symm (ASDGeometry.normalUniformizingCoordinates ν z) := by
  obtain ⟨L,hL⟩ := original_normal_uniformizing_invertible_derivative hν z hz
  have hf := ASDGeometry.normalUniformizingCoordinates_contDiffAt ν hz
  let e := hf.toOpenPartialHomeomorph (f' := L) (ASDGeometry.normalUniformizingCoordinates ν) hL (by simp)
  refine ⟨e,hf.mem_toOpenPartialHomeomorph_source (f' := L) hL (by simp),fun _ => rfl,?_⟩
  exact hf.to_localInverse (f' := L) hL (by simp)

#print axioms original_normal_uniformizing_smooth_local_inverse
run_cmd Lean.logInfo "AGY30:ACTUAL_RADIUS_PRESERVING_UNIFORMIZING_MAP_SMOOTH_LOCAL_INVERSE_NOT_PASS"
end ActualNormalUniformizingLocalInverse

section ActualAmbientCoverLocalInverse

set_option maxHeartbeats 600000 in
/-- A smooth local inverse of the same actual ambient uniformizing map.
It is obtained by composing the genuine normal-cover inverse with the
inverse of the original adapted chart. -/
theorem original_uniformizing_map_smooth_local_inverse
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C,
      ∃ e : OpenPartialHomeomorph (Model 4) (Completion.Ambient disk),
        z.val ∈ e.source ∧ (∀ x, e x = ASDGeometry.uniformizingMap G ν C x) ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ e.symm (ASDGeometry.uniformizingMap G ν C z.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z
  have hn : ASDGeometry.normalProjection z.val ≠ 0 :=
    ((Set.ext_iff.mp (original_off_axis_source_eq ν C) z.val).mp z.property).2
  obtain ⟨e,hes,heval,heinv⟩ := original_normal_uniformizing_smooth_local_inverse hν z.val hn
  have hefun : (e : Model 4 → Model 4) = ASDGeometry.normalUniformizingCoordinates ν := funext heval
  have hs : z.val ∈ (e.trans C.chart).source := by
    refine ⟨hes,?_⟩
    simpa [ASDGeometry.uniformizingSource,heval] using z.property.1
  have ht : ASDGeometry.uniformizingMap G ν C z.val ∈ C.chart.target :=
    C.chart.map_source z.property.1
  have hinv : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ C.chart.symm
      (ASDGeometry.uniformizingMap G ν C z.val) :=
    C.smooth_inverse.contMDiffAt (C.chart.open_target.mem_nhds ht)
  have hnormalinv : ContMDiffAt 𝓘(ℝ,Model 4) 𝓘(ℝ,Model 4) ∞ e.symm
      (C.chart.symm (ASDGeometry.uniformizingMap G ν C z.val)) := by
    have hh : C.chart.symm (ASDGeometry.uniformizingMap G ν C z.val) =
        ASDGeometry.normalUniformizingCoordinates ν z.val := C.chart.left_inv z.property.1
    rw [hh]
    exact heinv.contMDiffAt
  refine ⟨e.trans C.chart,hs,?_,?_⟩
  · intro x
    change C.chart (e x) = C.chart (ASDGeometry.normalUniformizingCoordinates ν x)
    rw [heval]
  · change ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ (e.symm ∘ C.chart.symm)
      (ASDGeometry.uniformizingMap G ν C z.val)
    exact hnormalinv.comp _ hinv

#print axioms original_uniformizing_map_smooth_local_inverse
run_cmd Lean.logInfo "AGY30:ACTUAL_AMBIENT_UNIFORMIZING_MAP_SMOOTH_LOCAL_INVERSE_NOT_PASS"
end ActualAmbientCoverLocalInverse

section SameRawActualCoverMetric

set_option maxHeartbeats 600000 in
/-- The constructed full-axis metric is supplied on the very atlas of
the same original Raw, using its actual atlasReduction pin. -/
theorem same_original_raw_atlas_has_smooth_cover_metric
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    ∀ s : Completion.Surface disk, ∃ gc : SmoothMetric (n := 4) (Model 4),
      ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart) (u v : Model 4),
        S.metricData.metric.tensor (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
          (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z u)
          (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z v) =
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro s
  obtain ⟨gc,hgc⟩ := same_original_normal_cover_has_smooth_metric
    S.completion ν S.metricData hS.metric s
  refine ⟨gc,?_⟩
  rw [hS.atlasReduction.1 s]
  exact hgc

#print axioms same_original_raw_atlas_has_smooth_cover_metric
run_cmd Lean.logInfo "AGY30:SAME_RAW_ACTUAL_ATLAS_FULL_AXIS_METRIC_VALUE_SUPPLY_NOT_PASS"
end SameRawActualCoverMetric

section ActualNativePullbackCalculus
variable {M : Type u} {N : Type v}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]

set_option maxHeartbeats 300000 in
theorem original_mfderiv_applied_to_pullback (f : M → N) (q : M)
    (hfi : (mfderiv (𝓡 4) (𝓡 4) f q).IsInvertible)
    (X : ∀ p : N, TangentSpace (𝓡 4) p) :
    mfderiv (𝓡 4) (𝓡 4) f q (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X q) = X (f q) := by
  obtain ⟨e,he⟩ := hfi
  simp only [_root_.VectorField.mpullback_apply,← he,ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]

set_option maxHeartbeats 300000 in
/-- The actual scalar directional derivative is natural under the same
native invertible differential and vector-field pullback. -/
theorem original_scalar_directional_derivative_pullback
    (f : M → N) (q : M) (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f q)
    (hfi : (mfderiv (𝓡 4) (𝓡 4) f q).IsInvertible)
    (h : N → ℝ) (hh : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) h (f q))
    (X : ∀ p : N, TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) (h ∘ f) q (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X q) =
      mvfderiv (𝓡 4) h (f q) (X (f q)) := by
  rw [mvfderiv_comp_apply q hh hf,original_mfderiv_applied_to_pullback f q hfi X]

set_option maxHeartbeats 300000 in
theorem original_native_metric_pullback_pairing_germ
    (gM : SmoothMetric (n := 4) M) (gN : SmoothMetric (n := 4) N)
    (f : M → N) (U : Set M) (hU : IsOpen U) (q : M) (hq : q ∈ U)
    (hfi : ∀ p ∈ U, (mfderiv (𝓡 4) (𝓡 4) f p).IsInvertible)
    (hmetric : ∀ p ∈ U, ∀ (u v : TangentSpace (𝓡 4) p), gM.tensor p u v =
      gN.tensor (f p) (mfderiv (𝓡 4) (𝓡 4) f p u) (mfderiv (𝓡 4) (𝓡 4) f p v))
    (X Y : ∀ p : N, TangentSpace (𝓡 4) p) :
    (fun p => gM.tensor p (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X p)
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y p)) =ᶠ[𝓝 q]
      (fun p => gN.tensor (f p) (X (f p)) (Y (f p))) := by
  filter_upwards [hU.mem_nhds hq] with p hp
  rw [hmetric p hp,original_mfderiv_applied_to_pullback f p (hfi p hp) X,
    original_mfderiv_applied_to_pullback f p (hfi p hp) Y]

set_option maxHeartbeats 300000 in
theorem original_native_metric_pairing_mdifferentiableAt
    (g : SmoothMetric (n := 4) M) (q : M)
    (X Y : CovariantSobolev.VectorField (n := 4) (M := M))
    (hX : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) M)) q)
    (hY : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) M)) q) :
    MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (fun p => g.tensor p (X p) (Y p)) q := by
  let e := extChartAt (𝓡 4) q
  have hchart := LeviCivitaKoszul.chartPair_differentiableAt g q X Y hX hY
  have he : MDifferentiableAt (𝓡 4) 𝓘(ℝ,Model 4) e q :=
    (contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model 4) q)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ)
      (fun p => LeviCivitaKoszul.chartPair g q X Y (e p)) q :=
    (mdifferentiableAt_iff_differentiableAt.mpr hchart).comp q he
  have hgerm : (fun p => LeviCivitaKoszul.chartPair g q X Y (e p)) =ᶠ[𝓝 q]
      (fun p => g.tensor p (X p) (Y p)) := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓡 4) q).mem_nhds
      (mem_extChartAt_source q)] with p hp
    rw [LeviCivitaKoszul.chartPair_eq g q X Y (e p) (e.map_source hp),e.left_inv hp]
  exact hc.congr_of_eventuallyEq hgerm.symm

#print axioms original_scalar_directional_derivative_pullback
#print axioms original_native_metric_pairing_mdifferentiableAt
run_cmd Lean.logInfo "AGY30:SAME_NATIVE_METRIC_PAIRING_DIRECTIONAL_PULLBACK_CALCULUS_NOT_PASS"
end ActualNativePullbackCalculus

section ActualMetricPullbackDirectionalPairing
variable {M : Type u} {N : Type v}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]

set_option maxHeartbeats 300000 in
theorem original_mvfderiv_eq_of_scalar_germ {f g : M → ℝ} {q : M}
    (he : f =ᶠ[𝓝 q] g) : mvfderiv (𝓡 4) f q = mvfderiv (𝓡 4) g q := by
  have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))
  ext v
  have hv := congrArg (fun L => L v) hd
  have hto (x a : ℝ) : NormedSpace.fromTangentSpace (𝕜 := ℝ) x a = a := rfl
  simpa [mvfderiv,hto,tangentSpaceCast] using hv

set_option maxHeartbeats 600000 in
/-- Each differentiated metric pairing in the native Koszul formula is
carried by the same actual map, metric pullback and inverse differential. -/
theorem original_native_metric_pairing_directional_pullback
    (gM : SmoothMetric (n := 4) M) (gN : SmoothMetric (n := 4) N)
    (f : M → N) (U : Set M) (hU : IsOpen U) (q : M) (hq : q ∈ U)
    (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f q)
    (hfi : ∀ p ∈ U, (mfderiv (𝓡 4) (𝓡 4) f p).IsInvertible)
    (hmetric : ∀ p ∈ U, ∀ (u v : TangentSpace (𝓡 4) p), gM.tensor p u v =
      gN.tensor (f p) (mfderiv (𝓡 4) (𝓡 4) f p u) (mfderiv (𝓡 4) (𝓡 4) f p v))
    (X Y Z : ∀ p : N, TangentSpace (𝓡 4) p)
    (hY : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) N)) (f q))
    (hZ : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p,Z p⟩ : TangentBundle (𝓡 4) N)) (f q)) :
    mvfderiv (𝓡 4) (fun p => gM.tensor p (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y p)
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Z p)) q
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X q) =
      mvfderiv (𝓡 4) (fun p => gN.tensor p (Y p) (Z p)) (f q) (X (f q)) := by
  have he := original_native_metric_pullback_pairing_germ gM gN f U hU q hq hfi hmetric Y Z
  rw [original_mvfderiv_eq_of_scalar_germ he]
  exact original_scalar_directional_derivative_pullback f q hf (hfi q hq)
    (fun p => gN.tensor p (Y p) (Z p))
    (original_native_metric_pairing_mdifferentiableAt gN (f q) Y Z hY hZ) X

#print axioms original_native_metric_pairing_directional_pullback
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_KOSZUL_DIRECTIONAL_METRIC_PAIRING_PULLBACK_NOT_PASS"
end ActualMetricPullbackDirectionalPairing

section ActualNativeKoszulPullback
variable {M : Type u} {N : Type v}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]

set_option maxHeartbeats 600000 in
/-- The full native Levi-Civita pairing transforms under the actual
local metric pullback. All three directional terms and all three actual
Lie brackets are transported by the same original map. -/
theorem original_native_levi_civita_pullback_pairing
    (gM : SmoothMetric (n := 4) M) (gN : SmoothMetric (n := 4) N)
    (f : M → N) (U : Set M) (hU : IsOpen U) (q : M) (hq : q ∈ U)
    (hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f q)
    (hfi : ∀ p ∈ U, (mfderiv (𝓡 4) (𝓡 4) f p).IsInvertible)
    (hmetric : ∀ p ∈ U, ∀ (u v : TangentSpace (𝓡 4) p), gM.tensor p u v =
      gN.tensor (f p) (mfderiv (𝓡 4) (𝓡 4) f p u) (mfderiv (𝓡 4) (𝓡 4) f p v))
    (X Y Z : ∀ p : N, TangentSpace (𝓡 4) p)
    (hX : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) N)) (f q))
    (hY : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) N)) (f q))
    (hZ : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p,Z p⟩ : TangentBundle (𝓡 4) N)) (f q)) :
    gM.tensor q
      (CovariantSobolev.leviCivitaFormula gM (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y)
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X) q)
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Z q) =
    gN.tensor (f q) (CovariantSobolev.leviCivitaFormula gN Y X (f q)) (Z (f q)) := by
  letI : IsManifold (𝓡 4) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  letI : IsManifold (𝓡 4) (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  let pX := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X
  let pY := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y
  let pZ := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Z
  have hpX := hX.mpullback_vectorField hf (hfi q hq) (by simp)
  have hpY := hY.mpullback_vectorField hf (hfi q hq) (by simp)
  have hpZ := hZ.mpullback_vectorField hf (hfi q hq) (by simp)
  have hbrXZ := _root_.VectorField.mpullback_mlieBracket (I := 𝓡 4) (I' := 𝓡 4) hX hZ hf (by simp)
  have hbrYX := _root_.VectorField.mpullback_mlieBracket (I := 𝓡 4) (I' := 𝓡 4) hY hX hf (by simp)
  have hbrZY := _root_.VectorField.mpullback_mlieBracket (I := 𝓡 4) (I' := 𝓡 4) hZ hY hf (by simp)
  have hpoint (A B : ∀ p : N, TangentSpace (𝓡 4) p) :
      gM.tensor q (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f A q)
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f B q) = gN.tensor (f q) (A (f q)) (B (f q)) :=
    (original_native_metric_pullback_pairing_germ gM gN f U hU q hq hfi hmetric A B).eq_of_nhds
  rw [LeviCivitaKoszul.koszul gM q pX pY pZ hpX hpY hpZ,
    LeviCivitaKoszul.koszul gN (f q) X Y Z hX hY hZ]
  rw [original_native_metric_pairing_directional_pullback gM gN f U hU q hq
      (hf.mdifferentiableAt (by simp)) hfi hmetric X Y Z hY hZ,
    original_native_metric_pairing_directional_pullback gM gN f U hU q hq
      (hf.mdifferentiableAt (by simp)) hfi hmetric Y Z X hZ hX,
    original_native_metric_pairing_directional_pullback gM gN f U hU q hq
      (hf.mdifferentiableAt (by simp)) hfi hmetric Z X Y hX hY]
  rw [← hbrXZ,← hbrYX,← hbrZY]
  rw [hpoint Y _,hpoint Z _,hpoint X _]

#print axioms original_native_levi_civita_pullback_pairing
run_cmd Lean.logInfo "AGY30:ORIGINAL_NATIVE_LEVI_CIVITA_FULL_KOSZUL_PULLBACK_PAIRING_NOT_PASS"
end ActualNativeKoszulPullback

section ActualNativeLeviCivitaNaturality
variable {M : Type u} {N : Type v}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]

set_option maxHeartbeats 600000 in
/-- Equality of the actual native Levi-Civita vectors under the same
local metric pullback.  Positive definiteness turns the proved Koszul
pairing identities into equality in the original tangent fiber. -/
theorem original_native_levi_civita_pullback
    (gM : SmoothMetric (n := 4) M) (gN : SmoothMetric (n := 4) N)
    (f : M → N) (U : Set M) (hU : IsOpen U) (q : M) (hq : q ∈ U)
    (hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ f q)
    (hfi : ∀ p ∈ U, (mfderiv (𝓡 4) (𝓡 4) f p).IsInvertible)
    (hmetric : ∀ p ∈ U, ∀ (u v : TangentSpace (𝓡 4) p), gM.tensor p u v =
      gN.tensor (f p) (mfderiv (𝓡 4) (𝓡 4) f p u) (mfderiv (𝓡 4) (𝓡 4) f p v))
    (X Y : ∀ p : N, TangentSpace (𝓡 4) p)
    (hX : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) N)) (f q))
    (hY : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) N)) (f q)) :
    CovariantSobolev.leviCivitaFormula gM (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y)
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X) q =
    _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (CovariantSobolev.leviCivitaFormula gN Y X) q := by
  let A := CovariantSobolev.leviCivitaFormula gM (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y)
    (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X) q
  let B := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (CovariantSobolev.leviCivitaFormula gN Y X) q
  let d := A-B
  let w := mfderiv (𝓡 4) (𝓡 4) f q d
  let Z := FiberBundle.extend (Model 4) w
  have hZ : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p,Z p⟩ : TangentBundle (𝓡 4) N)) (f q) :=
    FiberBundle.mdifferentiableAt_extend (𝓡 4) (Model 4) w
  have hZv : Z (f q) = w := FiberBundle.extend_apply_self _ _
  have hpZ : _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Z q = d := by
    rw [_root_.VectorField.mpullback_apply,hZv]
    exact (hfi q hq).inverse_apply_eq.mpr rfl
  have hA := original_native_levi_civita_pullback_pairing gM gN f U hU q hq hf hfi hmetric X Y Z hX hY hZ
  have hB := (original_native_metric_pullback_pairing_germ gM gN f U hU q hq hfi hmetric
    (CovariantSobolev.leviCivitaFormula gN Y X) Z).eq_of_nhds
  rw [hpZ] at hA hB
  have he : gM.tensor q A d = gM.tensor q B d := hA.trans hB.symm
  have hz : gM.tensor q d d = 0 := by
    change gM.tensor q (A-B) d = 0
    have hlin : gM.tensor q (A-B) = gM.tensor q A-gM.tensor q B := (gM.tensor q).map_sub A B
    rw [hlin]
    change gM.tensor q A d-gM.tensor q B d = 0
    rw [he,sub_self]
  have hd : d = 0 := by
    by_contra hn
    have hp := gM.positive q d hn
    linarith
  exact sub_eq_zero.mp hd

#print axioms original_native_levi_civita_pullback
run_cmd Lean.logInfo "AGY30:SAME_ACTUAL_NATIVE_LEVI_CIVITA_PULLBACK_VECTOR_EQUALITY_NOT_PASS"
end ActualNativeLeviCivitaNaturality

section ActualComplementCoverLocalInverse

set_option maxHeartbeats 600000 in
/-- The same actual cover is a smooth local coordinate map into the
literal original complement, with its actual subtype inclusion. -/
theorem original_complement_uniformizing_map_smooth_local_inverse
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C,
      ∃ e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G),
        z.val ∈ e.source ∧
        (∀ w : ASDAdjoint.OffAxisSource (G := G) ν C, w.val ∈ e.source →
          e w.val = ASDAdjoint.coverPoint ν C w) ∧
        ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ e z.val ∧
        ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ e.symm (ASDAdjoint.coverPoint ν C z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z
  let p0 := ASDAdjoint.coverPoint ν C z
  let inc : OpenPartialHomeomorph (ASDGeometry.Complement G) (Completion.Ambient disk) :=
    G.complementOpen.openPartialHomeomorphSubtypeCoe ⟨p0⟩
  have htarget : inc.target = (range (Completion.surfaceMap disk))ᶜ := by
    simp [inc,Completion.Geometry.complementOpen]
  have hincval (p : ASDGeometry.Complement G) : inc p = p.val := rfl
  obtain ⟨e,hes,heval,heinv⟩ := original_uniformizing_map_smooth_local_inverse G hν C z
  let en := e.trans inc.symm
  have hns : z.val ∈ en.source := by
    refine ⟨hes,?_⟩
    simpa [htarget,heval] using z.property.2
  have hval (x : Model 4) (hx : x ∈ en.source) : (en x).val = ASDGeometry.uniformizingMap G ν C x := by
    have ht : e x ∈ inc.target := by simpa using hx.2
    change inc (inc.symm (e x)) = ASDGeometry.uniformizingMap G ν C x
    exact (inc.right_inv ht).trans (heval x)
  have hp0 : p0.val ∈ inc.target := by
    rw [htarget]
    exact p0.property
  have hgerm : (Subtype.val ∘ inc.symm : Completion.Ambient disk → Completion.Ambient disk) =ᶠ[𝓝 p0.val] id := by
    filter_upwards [inc.open_target.mem_nhds hp0] with p hp
    exact inc.right_inv hp
  have hincinv : ContMDiffAt (𝓡 4) (𝓡 4) ∞ inc.symm p0.val :=
    (ContMDiffAt.subtypeVal_comp_iff G.complementOpen inc.symm p0.val).mp
      (contMDiffAt_id.congr_of_eventuallyEq hgerm)
  have hn : ASDGeometry.normalProjection z.val ≠ 0 :=
    ((Set.ext_iff.mp (original_off_axis_source_eq ν C) z.val).mp z.property).2
  have hefun : (e : Model 4 → Completion.Ambient disk) = ASDGeometry.uniformizingMap G ν C := funext heval
  have heforward : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ e z.val := by
    rw [hefun]
    exact ASDGeometry.uniformizingMap_contMDiffAt G ν C z.property.1 hn
  have hepoint : e z.val = p0.val := heval z.val
  have hincinv' : ContMDiffAt (𝓡 4) (𝓡 4) ∞ inc.symm (e z.val) := by
    rw [hepoint]
    exact hincinv
  have hforward : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ en z.val := hincinv'.comp _ heforward
  have hinc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk) p0 :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)).contMDiffAt
  have hinverse : ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞ en.symm p0 := by
    change ContMDiffAt (𝓡 4) 𝓘(ℝ,Model 4) ∞
      (e.symm ∘ (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk)) p0
    exact heinv.comp (f := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk)) p0 hinc
  exact ⟨en,hns,fun w hw => Subtype.ext (hval w.val hw),hforward,hinverse⟩

#print axioms original_complement_uniformizing_map_smooth_local_inverse
run_cmd Lean.logInfo "AGY30:ACTUAL_ORIGINAL_COMPLEMENT_COVER_SMOOTH_LOCAL_COORDINATE_AND_INVERSE_NOT_PASS"
end ActualComplementCoverLocalInverse

section ActualLocalCoordinateDifferential
variable {M : Type u} {N : Type v}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]

set_option maxHeartbeats 600000 in
/-- The same native differential of a smooth local coordinate with smooth
inverse is invertible, without placing a norm instance on native tangent fibers. -/
theorem original_smooth_local_coordinate_mfderiv_invertible
    (e : OpenPartialHomeomorph M N) (q : M) (hq : q ∈ e.source)
    (hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e q)
    (hg : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e.symm (e q)) :
    (mfderiv (𝓡 4) (𝓡 4) e q).IsInvertible := by
  have he : e.symm ∘ e =ᶠ[𝓝 q] id := by
    filter_upwards [e.open_source.mem_nhds hq] with p hp
    exact e.left_inv hp
  have hd := he.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [mfderiv_comp q (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))] at hd
  have hleft (v : TangentSpace (𝓡 4) q) :
      mfderiv (𝓡 4) (𝓡 4) e.symm (e q) (mfderiv (𝓡 4) (𝓡 4) e q v) = v := by
    have hv := congrArg (fun L => L v) hd
    simpa [mfderiv_id,tangentSpaceCast] using hv
  let S := TangentSpace (𝓡 4) q
  let T := TangentSpace (𝓡 4) (e q)
  let cS := tangentSpaceCastModel (𝓡 4) q
  let cT := tangentSpaceCastModel (𝓡 4) (e q)
  letI : FiniteDimensional ℝ S := FiniteDimensional.of_injective cS.toLinearMap cS.injective
  letI : FiniteDimensional ℝ T := FiniteDimensional.of_injective cT.toLinearMap cT.injective
  let L := mfderiv (𝓡 4) (𝓡 4) e q
  have hi : Function.Injective L := by
    intro u v huv
    exact (hleft u).symm.trans ((congrArg (mfderiv (𝓡 4) (𝓡 4) e.symm (e q)) huv).trans (hleft v))
  have hdim : Module.finrank ℝ S = Module.finrank ℝ T :=
    cS.toLinearEquiv.finrank_eq.trans cT.toLinearEquiv.finrank_eq.symm
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

set_option maxHeartbeats 600000 in
theorem original_open_inclusion_mfderiv_invertible (U : TopologicalSpace.Opens N) (q : U) :
    (mfderiv (𝓡 4) (𝓡 4) (Subtype.val : U → N) q).IsInvertible := by
  let e := U.openPartialHomeomorphSubtypeCoe ⟨q⟩
  have hs : q ∈ e.source := by simp [e]
  have ht : q.val ∈ e.target := by simpa [e] using q.property
  have he : (Subtype.val ∘ e.symm : N → N) =ᶠ[𝓝 q.val] id := by
    filter_upwards [e.open_target.mem_nhds ht] with p hp
    exact e.right_inv hp
  have hf : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e q :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := U)).contMDiffAt
  have hg : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e.symm (e q) :=
    (ContMDiffAt.subtypeVal_comp_iff U e.symm q.val).mp
      (contMDiffAt_id.congr_of_eventuallyEq he)
  exact original_smooth_local_coordinate_mfderiv_invertible e q hs hf hg

#print axioms original_open_inclusion_mfderiv_invertible
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_LOCAL_COORDINATE_AND_OPEN_INCLUSION_INVERTIBLE_MFDERIV_NOT_PASS"
end ActualLocalCoordinateDifferential

section ActualComplementCoverDifferential

theorem original_off_axis_source_isOpen
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    IsOpen (ASDAdjoint.OffAxisSource (G := G) ν C) := by
  rw [original_off_axis_source_eq]
  have hn : IsOpen {z : Model 4 | ASDGeometry.normalProjection z ≠ 0} :=
    (isClosed_eq ASDGeometry.normalProjection.continuous continuous_const).isOpen_compl
  exact (ASDGeometry.uniformizingSource_isOpen G ν C).inter hn

set_option maxHeartbeats 600000 in
/-- Any smooth map into the literal complement with the actual cover
germ has exactly the original native coverTangent as its differential. -/
theorem original_complement_cover_mfderiv_eq_native_coverTangent
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C)
      (f : Model 4 → ASDGeometry.Complement G),
      ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f z.val →
      (Subtype.val ∘ f : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 z.val]
        ASDGeometry.uniformizingMap G ν C →
      ∀ v : Model 4,
        mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) =
          ASDAdjoint.coverTangent ν C z v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z f hf hval v
  let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient disk)
  have hinc : ContMDiffAt (𝓡 4) (𝓡 4) ∞ inc (f z.val) :=
    (contMDiff_subtype_val (I := 𝓡 4) (U := G.complementOpen)).contMDiffAt
  have hi : (mfderiv (𝓡 4) (𝓡 4) inc (f z.val)).IsInvertible :=
    original_open_inclusion_mfderiv_invertible G.complementOpen (f z.val)
  have hp : f z.val = ASDAdjoint.coverPoint ν C z := Subtype.ext hval.eq_of_nhds
  have hd := hval.mfderiv_eq (I := 𝓘(ℝ,Model 4)) (I' := 𝓡 4)
  rw [mfderiv_comp z.val (hinc.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))] at hd
  have hv : mfderiv (𝓡 4) (𝓡 4) inc (f z.val)
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) =
      ASDGeometry.uniformizingDerivative G ν C z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) := by
    have hh := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) hd
    simpa [inc,ASDGeometry.uniformizingDerivative,ContinuousLinearMap.comp_apply,tangentSpaceCast] using hh
  have htransport (a : Model 4) : ASDGeometry.inclusionDerivativeInverse G (f z.val) a =
      ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint ν C z) a :=
    congrArg (fun p : ASDGeometry.Complement G => (show Model 4 from ASDGeometry.inclusionDerivativeInverse G p a)) hp
  calc
    _ = (mfderiv (𝓡 4) (𝓡 4) inc (f z.val)).inverse
        (ASDGeometry.uniformizingDerivative G ν C z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) :=
      (hi.inverse_apply_eq.mpr hv.symm).symm
    _ = _ := htransport _

#print axioms original_complement_cover_mfderiv_eq_native_coverTangent
run_cmd Lean.logInfo "AGY30:ACTUAL_COMPLEMENT_COVER_MFDERIV_EXACT_ORIGINAL_NATIVE_COVERTANGENT_NOT_PASS"
end ActualComplementCoverDifferential

section ActualNativeMetricIsometryInvertible
variable {M : Type u} {N : Type v}
  [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [TopologicalSpace N] [ChartedSpace (Model 4) N]

set_option maxHeartbeats 600000 in
/-- An exact isometry of two actual positive four-dimensional tangent
metrics is a native continuous linear equivalence. -/
theorem original_native_metric_isometry_invertible
    (gM : SmoothMetric (n := 4) M) (gN : SmoothMetric (n := 4) N)
    (p : M) (q : N) (L : TangentSpace (𝓡 4) p →L[ℝ] TangentSpace (𝓡 4) q)
    (hL : ∀ u v, gM.tensor p u v = gN.tensor q (L u) (L v)) : L.IsInvertible := by
  have hi : Function.Injective L := by
    intro u v huv
    have hzero : L (u-v) = 0 := by rw [map_sub,huv,sub_self]
    have he := hL (u-v) (u-v)
    rw [hzero] at he
    have hg : gM.tensor p (u-v) (u-v) = 0 := by simpa using he
    have huv' : u-v = 0 := by
      by_contra hn
      have hp := gM.positive p (u-v) hn
      linarith
    exact sub_eq_zero.mp huv'
  let S := TangentSpace (𝓡 4) p
  let T := TangentSpace (𝓡 4) q
  let cS := tangentSpaceCastModel (𝓡 4) p
  let cT := tangentSpaceCastModel (𝓡 4) q
  letI : FiniteDimensional ℝ S := FiniteDimensional.of_injective cS.toLinearMap cS.injective
  letI : FiniteDimensional ℝ T := FiniteDimensional.of_injective cT.toLinearMap cT.injective
  have hdim : Module.finrank ℝ S = Module.finrank ℝ T :=
    cS.toLinearEquiv.finrank_eq.trans cT.toLinearEquiv.finrank_eq.symm
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

#print axioms original_native_metric_isometry_invertible
run_cmd Lean.logInfo "AGY30:SAME_ACTUAL_POSITIVE_NATIVE_METRIC_ISOMETRY_INVERTIBLE_NOT_PASS"
end ActualNativeMetricIsometryInvertible

section ActualComplementCoverNeighborhood

set_option maxHeartbeats 600000 in
/-- A single actual cover coordinate is smooth at every point of an
open punctured neighborhood, and every differential is the same original
native coverTangent. -/
theorem original_complement_cover_local_differential_data
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C,
      ∃ (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G)) (U : Set (Model 4)),
        IsOpen U ∧ z.val ∈ U ∧ U ⊆ ASDAdjoint.OffAxisSource (G := G) ν C ∧ U ⊆ e.source ∧
        ∀ (w : ASDAdjoint.OffAxisSource (G := G) ν C), w.val ∈ U →
          e w.val = ASDAdjoint.coverPoint ν C w ∧
          ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ e w.val ∧
          ∀ v : Model 4,
            mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e w.val
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm v) =
                ASDAdjoint.coverTangent ν C w v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro z
  obtain ⟨e,hes,heval,hef,hei⟩ := original_complement_uniformizing_map_smooth_local_inverse G hν C z
  let U := e.source ∩ ASDAdjoint.OffAxisSource (G := G) ν C
  have hU : IsOpen U := e.open_source.inter (original_off_axis_source_isOpen G ν C)
  refine ⟨e,U,hU,⟨hes,z.property⟩,fun _ hx => hx.2,fun _ hx => hx.1,?_⟩
  intro w hw
  have hgerm : (Subtype.val ∘ e : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 w.val]
      ASDGeometry.uniformizingMap G ν C := by
    filter_upwards [hU.mem_nhds hw] with p hp
    exact congrArg Subtype.val (heval ⟨p,hp.2⟩ hp.1)
  have hn : ASDGeometry.normalProjection w.val ≠ 0 :=
    ((Set.ext_iff.mp (original_off_axis_source_eq ν C) w.val).mp w.property).2
  have hforward : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ e w.val :=
    (ContMDiffAt.subtypeVal_comp_iff G.complementOpen e w.val).mp
      ((ASDGeometry.uniformizingMap_contMDiffAt G ν C w.property.1 hn).congr_of_eventuallyEq hgerm)
  exact ⟨heval w hw.1,hforward,
    original_complement_cover_mfderiv_eq_native_coverTangent G ν C w e hforward hgerm⟩

#print axioms original_complement_cover_local_differential_data
run_cmd Lean.logInfo "AGY30:SINGLE_ACTUAL_COMPLEMENT_COVER_COORDINATE_ALL_LOCAL_NATIVE_DIFFERENTIAL_VALUES_NOT_PASS"
end ActualComplementCoverNeighborhood

section ActualComplementCoverMetricPullback

set_option maxHeartbeats 600000 in
/-- The proved original cover-metric values give the exact metric
pullback for the actual complement-valued local cover map and its native
mfderiv, with the original base point and tangent values preserved. -/
theorem original_complement_cover_actual_metric_pullback
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) (g : ASDGeometry.Metric G)
    (gc : SmoothMetric (n := 4) (Model 4)) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    (∀ (w : ASDAdjoint.OffAxisSource (G := G) ν C) (u v : Model 4),
      g.tensor (ASDAdjoint.coverPoint ν C w) (ASDAdjoint.coverTangent ν C w u)
        (ASDAdjoint.coverTangent ν C w v) =
      gc.tensor w.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm v)) →
    ∀ (w : ASDAdjoint.OffAxisSource (G := G) ν C) (f : Model 4 → ASDGeometry.Complement G),
      ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f w.val →
      (Subtype.val ∘ f : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 w.val]
        ASDGeometry.uniformizingMap G ν C →
      ∀ u v : TangentSpace 𝓘(ℝ,Model 4) w.val,
        gc.tensor w.val u v = g.tensor (f w.val)
          (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f w.val u)
          (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f w.val v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hmetric w f hf hgerm u v
  let u0 := NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val u
  let v0 := NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val v
  have hu : (NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm u0 = u :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm_apply_apply u
  have hv : (NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm v0 = v :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm_apply_apply v
  have hdu := original_complement_cover_mfderiv_eq_native_coverTangent G ν C w f hf hgerm u0
  have hdv := original_complement_cover_mfderiv_eq_native_coverTangent G ν C w f hf hgerm v0
  rw [hu] at hdu
  rw [hv] at hdv
  have hgc := hmetric w u0 v0
  rw [hu,hv] at hgc
  have hp : f w.val = ASDAdjoint.coverPoint ν C w := Subtype.ext hgerm.eq_of_nhds
  have hbase (a b : Model 4) : g.tensor (f w.val) a b = g.tensor (ASDAdjoint.coverPoint ν C w) a b :=
    congrArg (fun p : ASDGeometry.Complement G => (show ℝ from g.tensor p a b)) hp
  calc
    _ = g.tensor (ASDAdjoint.coverPoint ν C w) (ASDAdjoint.coverTangent ν C w u0)
        (ASDAdjoint.coverTangent ν C w v0) := hgc.symm
    _ = _ := by
      rw [hdu,hdv]
      exact (hbase _ _).symm

#print axioms original_complement_cover_actual_metric_pullback
run_cmd Lean.logInfo "AGY30:SAME_ACTUAL_COMPLEMENT_COVER_NATIVE_MFDERIV_METRIC_PULLBACK_VALUES_NOT_PASS"
end ActualComplementCoverMetricPullback

section ActualComplementCoverLocalMetricData

set_option maxHeartbeats 600000 in
/-- The actual metric cover values supply all geometric hypotheses of
native LC naturality on one open punctured neighborhood of the original
cover point. Native differential and inverse identities are derived from
these same original pointwise cover-metric values. -/
theorem original_complement_cover_local_metric_data
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G) (g : ASDGeometry.Metric G)
    (gc : SmoothMetric (n := 4) (Model 4)) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    (∀ (w : ASDAdjoint.OffAxisSource (G := G) ν C) (u v : Model 4),
      g.tensor (ASDAdjoint.coverPoint ν C w) (ASDAdjoint.coverTangent ν C w u)
        (ASDAdjoint.coverTangent ν C w v) =
      gc.tensor w.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w.val).symm v)) →
    ∀ z : ASDAdjoint.OffAxisSource (G := G) ν C,
      ∃ (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement G)) (U : Set (Model 4)),
        IsOpen U ∧ z.val ∈ U ∧ U ⊆ ASDAdjoint.OffAxisSource (G := G) ν C ∧ U ⊆ e.source ∧
        (∀ w : ASDAdjoint.OffAxisSource (G := G) ν C, w.val ∈ U → e w.val = ASDAdjoint.coverPoint ν C w) ∧
        (∀ p ∈ U, ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ e p) ∧
        (∀ p ∈ U, (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e p).IsInvertible) ∧
        (∀ p ∈ U, ∀ u v : TangentSpace 𝓘(ℝ,Model 4) p,
          gc.tensor p u v = g.tensor (e p) (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e p u)
            (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e p v)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro hmetric z
  obtain ⟨e,U,hU,hz,hUOff,hUe,hdata⟩ := original_complement_cover_local_differential_data G hν C z
  have hgerm (w : ASDAdjoint.OffAxisSource (G := G) ν C) (hw : w.val ∈ U) :
      (Subtype.val ∘ e : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 w.val]
        ASDGeometry.uniformizingMap G ν C := by
    filter_upwards [hU.mem_nhds hw] with p hp
    exact congrArg Subtype.val (hdata ⟨p,hUOff hp⟩ hp).1
  have hf (p : Model 4) (hp : p ∈ U) : ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ e p :=
    (hdata ⟨p,hUOff hp⟩ hp).2.1
  have hgp (p : Model 4) (hp : p ∈ U) : ∀ u v : TangentSpace 𝓘(ℝ,Model 4) p,
      gc.tensor p u v = g.tensor (e p) (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e p u)
        (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e p v) :=
    original_complement_cover_actual_metric_pullback G ν C g gc hmetric ⟨p,hUOff hp⟩ e
      (hf p hp) (hgerm ⟨p,hUOff hp⟩ hp)
  refine ⟨e,U,hU,hz,hUOff,hUe,fun w hw => (hdata w hw).1,hf,?_,hgp⟩
  intro p hp
  exact original_native_metric_isometry_invertible gc g p (e p)
    (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e p) (hgp p hp)

#print axioms original_complement_cover_local_metric_data
run_cmd Lean.logInfo "AGY30:ACTUAL_COMPLEMENT_COVER_SUPPLIES_ALL_NATIVE_LC_LOCAL_GEOMETRY_NOT_PASS"
end ActualComplementCoverLocalMetricData

section SameRawActualCoverLeviCivita

set_option maxHeartbeats 600000 in
/-- The same original Raw supplies an actual full-axis metric and, near
every punctured cover point, the literal cover coordinate together with
the exact native Levi-Civita pullback identity. -/
theorem same_original_raw_cover_levi_civita_data
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    ∀ s : Completion.Surface disk, ∃ gc : SmoothMetric (n := 4) (Model 4),
      ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        ∃ (e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement S.completion)) (U : Set (Model 4)),
          IsOpen U ∧ z.val ∈ U ∧ U ⊆ ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart ∧
          U ⊆ e.source ∧
          (∀ w : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
            w.val ∈ U → e w.val = ASDAdjoint.coverPoint ν (S.atlas.charts s).chart w) ∧
          (∀ p ∈ U, ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ e p) ∧
          (∀ p ∈ U, (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e p).IsInvertible) ∧
          (∀ p ∈ U, ∀ u v : TangentSpace 𝓘(ℝ,Model 4) p,
            gc.tensor p u v = S.metricData.metric.tensor (e p)
              (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e p u) (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) e p v)) ∧
          (∀ p ∈ U, ∀ (X Y : ∀ q : ASDGeometry.Complement S.completion, TangentSpace (𝓡 4) q),
            MDifferentiableAt (𝓡 4) (𝓡 4).tangent
              (fun q => (⟨q,X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) (e p) →
            MDifferentiableAt (𝓡 4) (𝓡 4).tangent
              (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) (e p) →
            CovariantSobolev.leviCivitaFormula gc (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e Y)
              (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e X) p =
            _root_.VectorField.mpullback (𝓡 4) (𝓡 4) e
              (CovariantSobolev.leviCivitaFormula S.metricData.metric Y X) p) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro s
  obtain ⟨gc,hgc⟩ := same_original_raw_atlas_has_smooth_cover_metric S hS s
  refine ⟨gc,?_⟩
  intro z
  obtain ⟨e,U,hU,hz,hUOff,hUe,hread,hf,hfi,hmetric⟩ :=
    original_complement_cover_local_metric_data S.completion (Nat.ne_of_gt hS.metric.1)
      (S.atlas.charts s).chart S.metricData.metric gc hgc z
  refine ⟨e,U,hU,hz,hUOff,hUe,hread,hf,hfi,hmetric,?_⟩
  intro p hp X Y hX hY
  exact original_native_levi_civita_pullback gc S.metricData.metric e U hU p hp
    (hf p hp) hfi hmetric X Y hX hY

#print axioms same_original_raw_cover_levi_civita_data
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_SUPPLIES_ACTUAL_COVER_METRIC_AND_NATIVE_LC_PULLBACK_NOT_PASS"
end SameRawActualCoverLeviCivita

section OriginalLocalSectionGlobalExtension
universe w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type w} [∀ p, AddCommGroup (V p)] [∀ p, TopologicalSpace (V p)] [∀ p, Module ℝ (V p)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]

set_option maxHeartbeats 300000 in
/-- A genuinely smooth local bundle section can be used in the original
global smooth-section connection tests: an actual smooth bump supplies
a global section with the identical germ. -/
theorem original_local_smooth_section_has_global_germ
    (U : Set M) (hU : IsOpen U) (p : M) (hp : p ∈ U) (σ : ∀ q, V q)
    (hσ : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
      (fun q => (⟨q,σ q⟩ : TotalSpace F V)) U) :
    ∃ τ : ∀ q, V q,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞ (fun q => (⟨q,τ q⟩ : TotalSpace F V)) ∧
      (∀ᶠ q in 𝓝 p, τ q = σ q) := by
  obtain ⟨b,_,hbU⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) p).mem_iff.mp
    (hU.mem_nhds hp)
  have hτ := b.contMDiff.contMDiffOn.smul_section_of_tsupport hU hbU hσ
  refine ⟨fun q => b q • σ q,hτ,?_⟩
  filter_upwards [b.eventuallyEq_one] with q hq
  simp only [Pi.smul_apply,hq,Pi.one_apply,one_smul]

set_option maxHeartbeats 300000 in
/-- Every original tangent vector is the exact value of an actual
globally smooth vector field, using the same native tangent bundle. -/
theorem original_global_smooth_vector_field_with_value (p : M) (v : TangentSpace (𝓡 4) p) :
    ∃ Y : ∀ q : M, TangentSpace (𝓡 4) q,
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun q => (⟨q,Y q⟩ : TangentBundle (𝓡 4) M)) ∧ Y p = v := by
  obtain ⟨U,hU,hs⟩ := FiberBundle.exists_contMDiffOn_extend (𝓡 4) (Model 4) v (k := ∞)
  have hp : p ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
  obtain ⟨Y,hY,hgerm⟩ := original_local_smooth_section_has_global_germ
    (F := Model 4) (V := TangentSpace (𝓡 4) (M := M))
    (interior U) isOpen_interior p hp (FiberBundle.extend (Model 4) v) (hs.mono interior_subset)
  have he : p ∈ {q : M | Y q = FiberBundle.extend (Model 4) v q} := mem_of_mem_nhds hgerm
  exact ⟨Y,hY,he.trans (FiberBundle.extend_apply_self _ _)⟩

#print axioms original_local_smooth_section_has_global_germ
#print axioms original_global_smooth_vector_field_with_value
run_cmd Lean.logInfo "AGY30:ORIGINAL_LOCAL_SMOOTH_SECTION_GLOBAL_GERM_AND_ACTUAL_TANGENT_VALUE_EXTENSION_NOT_PASS"
end OriginalLocalSectionGlobalExtension

section ActualModelCoverChristoffel

set_option maxHeartbeats 300000 in
theorem original_model_chart_vector (a : Model 4)
    (X : CovariantSobolev.VectorField (n := 4) (M := Model 4)) :
    CovariantSobolev.chartVector a X =
      fun z => NormedSpace.fromTangentSpace (𝕜 := ℝ) z (X z) := by
  funext z
  simp [CovariantSobolev.chartVector,extChartAt_model_space_eq_id,mfderiv_id]

set_option maxHeartbeats 300000 in
theorem original_model_christoffel_fixed_chart (g : SmoothMetric (n := 4) (Model 4))
    (a z : Model 4) (out i j : Fin 4) :
    CovariantSobolev.christoffel g a z out i j = CovariantSobolev.christoffel g (0 : Model 4) z out i j := by
  have hm : CovariantSobolev.chartMetric g a = CovariantSobolev.chartMetric g (0 : Model 4) := by
    funext q i j
    simp [CovariantSobolev.chartMetric,chartFrame,extChartAt_model_space_eq_id,mfderiv_id]
  simp only [CovariantSobolev.christoffel,hm]

/-- The actual full-axis cover Christoffel contraction in the unchanged
Euclidean source coordinates. -/
def originalCoverChristoffel (g : SmoothMetric (n := 4) (Model 4)) (z u v : Model 4) : Model 4 :=
  ∑ out : Fin 4, (∑ i : Fin 4, ∑ j : Fin 4,
    CovariantSobolev.christoffel g (0 : Model 4) z out i j*u i*v j) •
      EuclideanSpace.basisFun (Fin 4) ℝ out

set_option maxHeartbeats 300000 in
theorem original_cover_christoffel_smooth (g : SmoothMetric (n := 4) (Model 4)) (u v : Model 4) :
    ContDiff ℝ ∞ (fun z => originalCoverChristoffel g z u v) := by
  have hc (out i j : Fin 4) : ContDiff ℝ ∞
      (fun z => CovariantSobolev.christoffel g (0 : Model 4) z out i j) := by
    apply contDiffOn_univ.mp
    simpa [extChartAt_model_space_eq_id] using ChartLeviCivita.christoffel_smooth g (0 : Model 4) out i j
  apply ContDiff.sum
  intro out hout
  have hs : ContDiff ℝ ∞ (fun z => ∑ i : Fin 4, ∑ j : Fin 4,
      CovariantSobolev.christoffel g (0 : Model 4) z out i j*u i*v j) := by
    apply ContDiff.sum
    intro i hi
    apply ContDiff.sum
    intro j hj
    exact ((hc out i j).mul contDiff_const).mul contDiff_const
  exact hs.smul (contDiff_const : ContDiff ℝ ∞ (fun _ : Model 4 => EuclideanSpace.basisFun (Fin 4) ℝ out))

set_option maxHeartbeats 600000 in
/-- The original native LC formula on the full cover is exactly its
ordinary coordinate derivative plus the same Christoffel contraction. -/
theorem original_model_levi_civita_coordinates
    (g : SmoothMetric (n := 4) (Model 4))
    (Y X : CovariantSobolev.VectorField (n := 4) (M := Model 4)) (q : Model 4) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) q (CovariantSobolev.leviCivitaFormula g Y X q) =
      ∑ out : Fin 4,
        (((fderiv ℝ (fun z => NormedSpace.fromTangentSpace (𝕜 := ℝ) z (Y z)) q
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (X q))) out)+
          ∑ i : Fin 4, ∑ j : Fin 4, CovariantSobolev.christoffel g (0 : Model 4) q out i j*
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (X q)) i*
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (Y q)) j) •
          EuclideanSpace.basisFun (Fin 4) ℝ out := by
  unfold CovariantSobolev.leviCivitaFormula
  simp only [extChartAt_model_space_eq_id,PartialEquiv.refl_coe,id_eq]
  rw [original_model_chart_vector q X,original_model_chart_vector q Y,map_sum]
  apply Finset.sum_congr rfl
  intro out hout
  rw [map_smul]
  simp [chartFrame,extChartAt_model_space_eq_id,mfderiv_id,original_model_christoffel_fixed_chart]

#print axioms original_cover_christoffel_smooth
#print axioms original_model_levi_civita_coordinates
run_cmd Lean.logInfo "AGY30:ACTUAL_FULL_AXIS_COVER_CHRISTOFFEL_SMOOTH_AND_NATIVE_LC_COORDINATE_FORMULA_NOT_PASS"
end ActualModelCoverChristoffel

section ActualCoverChristoffelBilinear

def originalCoverChristoffelLinear (g : SmoothMetric (n := 4) (Model 4)) (z : Model 4) :
    Model 4 →L[ℝ] Model 4 →L[ℝ] Model 4 :=
  ∑ out : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
    (innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i)).smulRight
      ((innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ j)).smulRight
        (CovariantSobolev.christoffel g (0 : Model 4) z out i j •
          EuclideanSpace.basisFun (Fin 4) ℝ out))

set_option maxHeartbeats 300000 in
theorem original_cover_christoffel_linear_value
    (g : SmoothMetric (n := 4) (Model 4)) (z u v : Model 4) :
    originalCoverChristoffelLinear g z u v = originalCoverChristoffel g z u v := by
  have hcoord (i : Fin 4) (w : Model 4) :
      innerSL ℝ (EuclideanSpace.basisFun (Fin 4) ℝ i) w = w i := EuclideanSpace.basisFun_inner (Fin 4) ℝ w i
  simp only [originalCoverChristoffelLinear,sum_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,hcoord,
    smul_smul,originalCoverChristoffel,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro out hout
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ring

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 300000 in
theorem original_cover_christoffel_linear_smooth (g : SmoothMetric (n := 4) (Model 4)) :
    ContDiff ℝ ∞ (originalCoverChristoffelLinear g) := by
  apply contDiff_clm_apply_iff.mpr
  intro u
  apply contDiff_clm_apply_iff.mpr
  intro v
  simpa only [original_cover_christoffel_linear_value] using original_cover_christoffel_smooth g u v

#print axioms original_cover_christoffel_linear_smooth
run_cmd Lean.logInfo "AGY30:ACTUAL_FULL_AXIS_COVER_CHRISTOFFEL_SMOOTH_BILINEAR_OPERATOR_NOT_PASS"
end ActualCoverChristoffelBilinear

section ActualFullAxisSecondCovariantModel

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The full-axis second covariant model built from the same smooth
first lift, actual cover connection and constructed cover LC coefficients.
Equality with the original native second jet is a separate value link. -/
theorem original_full_axis_second_covariant_model
    (g : SmoothMetric (n := 4) (Model 4)) (U : Set (Model 4)) (hU : IsOpen U)
    (F : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel) (hF : ContDiffOn ℝ ∞ F U)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (hB : ContDiffOn ℝ ∞ B U) :
    ∃ G2 : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel,
      ContDiffOn ℝ ∞ G2 U ∧ ∀ (z : Model 4) (v : Fin 2 → Model 4),
        G2 z v = fderiv ℝ F z (v 0) (v 1)+B z (v 0) (F z (v 1))-
          F z (originalCoverChristoffel g z (v 0) (v 1)) := by
  letI : NormedAddCommGroup ASDAdjoint.AdjointModel := inferInstance
  letI : NormedSpace ℝ ASDAdjoint.AdjointModel := inferInstance
  let L : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] ASDAdjoint.AdjointModel := fun z =>
    fderiv ℝ F z+(B z).bilinearComp (ContinuousLinearMap.id ℝ (Model 4)) (F z)-
      (ContinuousLinearMap.compL ℝ (Model 4) (Model 4) ASDAdjoint.AdjointModel (F z)).comp
        (originalCoverChristoffelLinear g z)
  have hb : ContDiffOn ℝ ∞
      (fun z => (B z).bilinearComp (ContinuousLinearMap.id ℝ (Model 4)) (F z)) U := by
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v
    exact (hB.clm_apply contDiffOn_const).clm_apply (hF.clm_apply contDiffOn_const)
  have hg : ContDiffOn ℝ ∞
      (fun z => (ContinuousLinearMap.compL ℝ (Model 4) (Model 4) ASDAdjoint.AdjointModel (F z)).comp
        (originalCoverChristoffelLinear g z)) U := by
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v
    exact hF.clm_apply (((original_cover_christoffel_linear_smooth g).contDiffOn.clm_apply
      contDiffOn_const).clm_apply contDiffOn_const)
  have hdf : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hF.fderiv_of_isOpen (m := ∞) hU (by simp)
  have hL : ContDiffOn ℝ ∞ L U := (hdf.add hb).sub hg
  let U1 : (Model 4 →L[ℝ] ASDAdjoint.AdjointModel) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel :=
    (continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let U2 : (Model 4 →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Model 4)
    ASDAdjoint.AdjointModel).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hpost : ContDiffOn ℝ ∞ (fun z => U1.comp (L z)) U := by
    apply contDiffOn_clm_apply.mpr
    intro u
    have hx : ContDiffOn ℝ ∞ (fun z => L z u) U := hL.clm_apply contDiffOn_const
    exact U1.contDiff.comp_contDiffOn hx
  have hU2 : ContDiff ℝ ∞ U2 := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := Model 4 →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel)
      (F := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel) U2
  have hG2 : ContDiffOn ℝ ∞ (fun z => U2 (U1.comp (L z))) U := hU2.comp_contDiffOn hpost
  refine ⟨fun z => U2 (U1.comp (L z)),hG2,?_⟩
  intro z v
  change fderiv ℝ F z (v 0) (v 1)+B z (v 0) (F z (v 1))-
    F z (originalCoverChristoffelLinear g z (v 0) (v 1)) = _
  rw [original_cover_christoffel_linear_value]

#print axioms original_full_axis_second_covariant_model
run_cmd Lean.logInfo "AGY30:ACTUAL_FULL_AXIS_SECOND_COVARIANT_MODEL_SMOOTH_NATIVE_VALUE_LINK_PENDING_NOT_PASS"
end ActualFullAxisSecondCovariantModel

section ActualNativeOneFormDerivativeEvaluation

set_option maxHeartbeats 300000 in
theorem original_model_levi_civita_derivative_add_christoffel
    (g : SmoothMetric (n := 4) (Model 4))
    (Y X : CovariantSobolev.VectorField (n := 4) (M := Model 4)) (q : Model 4) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) q (CovariantSobolev.leviCivitaFormula g Y X q) =
      fderiv ℝ (fun z => NormedSpace.fromTangentSpace (𝕜 := ℝ) z (Y z)) q
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (X q))+
      originalCoverChristoffel g q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (X q))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (Y q)) := by
  rw [original_model_levi_civita_coordinates]
  simp only [add_smul,Finset.sum_add_distrib,originalCoverChristoffel]
  congr 1
  exact (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr _

set_option maxHeartbeats 300000 in
/-- Evaluating an actual smooth adjoint one-form on an actual global
smooth vector field gives an admissible global test section for the
original cover-connection equality. -/
theorem original_smooth_one_form_evaluated_on_global_vector
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (T : ASDAdjoint.CovariantTensor E 1), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ASDAdjoint.SmoothSection E J (fun p => T p (fun _ => Y p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT Y hY
  exact contMDiffOn_univ.mp (AdjointTensorEvaluation.tensorEvaluation_contMDiffOn E J T hT
    Set.univ isOpen_univ (fun _ : Fin 1 => Y) (fun _ => hY.contMDiffOn))

set_option maxHeartbeats 300000 in
/-- The literal first derivative of an actual one-form, evaluated on
two native fields, has exactly one LC correction. -/
theorem original_native_one_form_derivative_evaluation
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G)
      (D : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))
      (T : ASDAdjoint.CovariantTensor E 1)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (q : ASDGeometry.Complement G)
      (X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
      MDifferentiableAt (𝓡 4) (𝓡 4).tangent
        (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
      AdjointFirstCovariantTensor.firstTensor E J g D T hT q ![X q,Y q] =
        D (fun p => T p (fun _ => Y p)) q (X q)-
          T q (fun _ => CovariantSobolev.leviCivitaFormula g Y X q) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g D T hT q X Y hX hY
  have hfields (i : Fin 2) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun p => (⟨p,(![X,Y] i) p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
    fin_cases i
    · exact hX
    · exact hY
  have he := AdjointFirstCovariantTensor.covariantStep_eq_firstTensor E J g D T hT q ![X,Y] hfields
  have htail : (fun i : Fin 1 => ![X,Y] i.succ) = (fun _ : Fin 1 => Y) := by
    funext i
    fin_cases i
    rfl
  have hvals : (fun i : Fin 2 => ![X,Y] i q) = ![X q,Y q] := by
    funext i
    fin_cases i <;> rfl
  rw [hvals] at he
  rw [← he]
  change D (fun p => T p (fun j : Fin 1 => ![X,Y] j.succ p)) q (X q)-
    (∑ i : Fin 1, T q (fun j => Function.update (fun k : Fin 1 => ![X,Y] k.succ) i
      (CovariantSobolev.leviCivitaFormula g (![X,Y] i.succ) X) j q)) = _
  congr 1
  · congr 1
    apply congrArg (fun σ : ASDAdjoint.Section E => D σ q)
    funext p
    apply congrArg (T p)
    funext j
    fin_cases j
    rfl
  · simp only [Fin.sum_univ_one]
    apply congrArg (T q)
    funext j
    fin_cases j
    rfl

#print axioms original_native_one_form_derivative_evaluation
run_cmd Lean.logInfo "AGY30:ACTUAL_ONE_FORM_GLOBAL_TEST_SECTION_AND_LITERAL_NATIVE_LC_CORRECTION_NOT_PASS"
end ActualNativeOneFormDerivativeEvaluation

section ActualCoverConnectionLocalGerm

set_option maxHeartbeats 300000 in
/-- The original global connection test can be read using a scalar
coordinate expression known only on an actual open cover neighborhood. -/
theorem actual_cover_connection_on_scalar_local_germ
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition E C J A D B →
    ∀ (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
    ∀ (f : Model 4 → ASDAdjoint.AdjointModel) (U : Set (Model 4)), IsOpen U →
    ∀ (hUOff : U ⊆ ASDAdjoint.OffAxisSource (G := G) ν C.chart),
      (∀ (w : Model 4) (hw : w ∈ U),
        f w = C.fiberIsometry ⟨w,hUOff hw⟩
          (T (ASDAdjoint.coverPoint ν C.chart ⟨w,hUOff hw⟩))) →
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ U → ∀ v : Model 4,
      C.fiberIsometry z (D.val T (ASDAdjoint.coverPoint ν C.chart z)
        (ASDAdjoint.coverTangent ν C.chart z v)) = fderiv ℝ f z.val v+B z.val v (f z.val) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C B hB T hT f U hU hUOff hread z hz v
  have he : ASDAdjoint.localLift E C T =ᶠ[𝓝 z.val] f := by
    filter_upwards [hU.mem_nhds hz] with w hw
    simp only [ASDAdjoint.localLift,dif_pos (hUOff hw)]
    exact (hread w hw).symm
  have hd : fderivWithin ℝ (ASDAdjoint.localLift E C T)
      (ASDAdjoint.OffAxisSource (G := G) ν C.chart) z.val = fderiv ℝ f z.val :=
    (fderivWithin_of_isOpen C.offAxis_open z.property).trans he.fderiv_eq
  calc
    _ = fderivWithin ℝ (ASDAdjoint.localLift E C T)
        (ASDAdjoint.OffAxisSource (G := G) ν C.chart) z.val v+
        B z.val v (ASDAdjoint.localLift E C T z.val) := (hB.2.2 T hT z v).symm
    _ = _ := by rw [hd,he.self_of_nhds]

set_option maxHeartbeats 300000 in
/-- The derivative of the vector-field coefficient cancels exactly
against the actual LC correction, leaving the full-axis second model. -/
theorem original_model_one_form_covariant_cancellation
    (g : SmoothMetric (n := 4) (Model 4))
    (F : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel)
    (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel)
    (Y X : CovariantSobolev.VectorField (n := 4) (M := Model 4)) (q : Model 4)
    (hF : DifferentiableAt ℝ F q)
    (hY : DifferentiableAt ℝ (fun z => NormedSpace.fromTangentSpace (𝕜 := ℝ) z (Y z)) q) :
    fderiv ℝ (fun z => F z (NormedSpace.fromTangentSpace (𝕜 := ℝ) z (Y z))) q
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (X q))+
      B q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (X q))
        (F q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (Y q)))-
      F q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (CovariantSobolev.leviCivitaFormula g Y X q)) =
      fderiv ℝ F q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (X q))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (Y q))+
      B q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (X q))
        (F q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (Y q)))-
      F q (originalCoverChristoffel g q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (X q))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (Y q))) := by
  rw [fderiv_clm_apply hF hY,original_model_levi_civita_derivative_add_christoffel]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,map_add]
  abel

#print axioms actual_cover_connection_on_scalar_local_germ
#print axioms original_model_one_form_covariant_cancellation
run_cmd Lean.logInfo "AGY30:ACTUAL_LOCAL_COVER_CONNECTION_GERM_AND_EXACT_LC_DERIVATIVE_CANCELLATION_NOT_PASS"
end ActualCoverConnectionLocalGerm

section ActualTensorCoverPullbackValue

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- A full-axis tensor lift evaluated on actual pulled-back native
fields reads the same original tensor on those fields.  The actual
cover values and native differential, including base points, are kept. -/
theorem original_tensor_cover_pullback_value
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G)
    {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega) (d : ℕ)
    (T : ASDAdjoint.CovariantTensor E d)
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin d => Model 4) ASDAdjoint.AdjointModel)
    (hread : ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin d → Model 4),
      F z.val v = C.fiberIsometry z
        (T (ASDAdjoint.coverPoint ν C.chart z) (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (f : Model 4 → ASDGeometry.Complement G) (U : Set (Model 4)) (hU : IsOpen U)
      (hUOff : U ⊆ ASDAdjoint.OffAxisSource (G := G) ν C.chart),
      (∀ (w : Model 4) (hw : w ∈ U), f w = ASDAdjoint.coverPoint ν C.chart ⟨w,hUOff hw⟩) →
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ U →
      ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f z.val →
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z.val).IsInvertible →
    ∀ (Y : Fin d → CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      F z.val (fun i => NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (Y i) z.val)) =
        C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => Y i (ASDAdjoint.coverPoint ν C.chart z))) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro f U hU hUOff hpoint z hz hf hfi Y
  have hgerm : (Subtype.val ∘ f : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 z.val]
      ASDGeometry.uniformizingMap G ν C.chart := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg Subtype.val (hpoint w hw)
  have hslot (i : Fin d) :
      ASDAdjoint.coverTangent ν C.chart z
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
          (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (Y i) z.val)) =
        Y i (ASDAdjoint.coverPoint ν C.chart z) := by
    have hd := original_complement_cover_mfderiv_eq_native_coverTangent G ν C.chart z f hf hgerm
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (Y i) z.val))
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hd
    have hb : @Eq (Model 4) (Y i (f z.val)) (Y i (ASDAdjoint.coverPoint ν C.chart z)) :=
      congrArg (fun p : ASDGeometry.Complement G => (show Model 4 from Y i p)) (hpoint z.val hz)
    exact hd.symm.trans ((original_mfderiv_applied_to_pullback f z.val hfi (Y i)).trans hb)
  rw [hread]
  apply congrArg (fun v => C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z) v))
  funext i
  exact hslot i

#print axioms original_tensor_cover_pullback_value
run_cmd Lean.logInfo "AGY30:ACTUAL_TENSOR_COVER_PULLBACK_VALUES_WITH_ORIGINAL_NATIVE_BASE_POINTS_NOT_PASS"
end ActualTensorCoverPullbackValue

section ActualCoverOneFormNativeValue

theorem original_one_tensor_curry_value
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel)
    (u : Model 4) :
    continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel F u = F (fun _ => u) := by
  rw [continuousMultilinearCurryFin1_apply]
  apply congrArg F
  funext i
  fin_cases i
  rfl

set_option maxHeartbeats 300000 in
theorem original_cover_tangent_on_pulled_back_field
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (f : Model 4 → ASDGeometry.Complement G) (U : Set (Model 4)) (hU : IsOpen U)
      (hUOff : U ⊆ ASDAdjoint.OffAxisSource (G := G) ν C),
      (∀ (w : Model 4) (hw : w ∈ U), f w = ASDAdjoint.coverPoint ν C ⟨w,hUOff hw⟩) →
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C), z.val ∈ U →
      ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f z.val →
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f z.val).IsInvertible →
    ∀ (Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ASDAdjoint.coverTangent ν C z (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y z.val)) = Y (ASDAdjoint.coverPoint ν C z) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro f U hU hUOff hpoint z hz hf hfi Y
  have hgerm : (Subtype.val ∘ f : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 z.val]
      ASDGeometry.uniformizingMap G ν C := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg Subtype.val (hpoint w hw)
  have hd := original_complement_cover_mfderiv_eq_native_coverTangent G ν C z f hf hgerm
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
      (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y z.val))
  simp only [ContinuousLinearEquiv.symm_apply_apply] at hd
  have hb : @Eq (Model 4) (Y (f z.val)) (Y (ASDAdjoint.coverPoint ν C z)) :=
    congrArg (fun p : ASDGeometry.Complement G => (show Model 4 from Y p)) (hpoint z.val hz)
  exact hd.symm.trans ((original_mfderiv_applied_to_pullback f z.val hfi Y).trans hb)

#print axioms original_cover_tangent_on_pulled_back_field
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_FIELD_COVERTANGENT_PULLBACK_VALUE_NOT_PASS"
end ActualCoverOneFormNativeValue

section ActualOneFormCovariantPullbackFormula

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The actual native derivative of an original smooth one-form pulls
back to the full-axis coordinate expression.  Both the section test and
the LC correction use the original connection and actual cover map. -/
theorem original_one_form_covariant_pullback_formula
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (B : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel),
      ASDAdjoint.CoverConnectionCondition E C J A D B →
    ∀ (T : ASDAdjoint.CovariantTensor E 1)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T)
      (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) ASDAdjoint.AdjointModel),
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource G ν C.chart) →
      (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 1 → Model 4),
        F z.val v = C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
          (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
    ∀ (gc : SmoothMetric (n := 4) (Model 4)) (f : Model 4 → ASDGeometry.Complement G)
      (U : Set (Model 4)) (hU : IsOpen U)
      (hUOff : U ⊆ ASDAdjoint.OffAxisSource (G := G) ν C.chart),
      (∀ (w : Model 4) (hw : w ∈ U), f w = ASDAdjoint.coverPoint ν C.chart ⟨w,hUOff hw⟩) →
      (∀ w ∈ U, ContMDiffAt 𝓘(ℝ,Model 4) (𝓡 4) ∞ f w) →
      (∀ w ∈ U, (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) f w).IsInvertible) →
    ∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart), z.val ∈ U →
    ∀ (X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      CovariantSobolev.leviCivitaFormula gc (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y)
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X) z.val =
        _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f (CovariantSobolev.leviCivitaFormula g Y X) z.val →
      let Fc := fun w => continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel (F w)
      let x := NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X z.val)
      let y := NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y z.val)
      C.fiberIsometry z (AdjointFirstCovariantTensor.firstTensor E J g D.val T hT
        (ASDAdjoint.coverPoint ν C.chart z) ![X (ASDAdjoint.coverPoint ν C.chart z),Y (ASDAdjoint.coverPoint ν C.chart z)]) =
        fderiv ℝ Fc z.val x y+B z.val x (Fc z.val y)-Fc z.val (originalCoverChristoffel gc z.val x y) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C B hB T hT F hF hread gc f U hU hUOff hpoint hf hfi z hz X Y hX hY hLC
  let Fc := fun w => continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel (F w)
  let pX := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X
  let pY := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y
  let xc := fun w => NormedSpace.fromTangentSpace (𝕜 := ℝ) w (pX w)
  let yc := fun w => NormedSpace.fromTangentSpace (𝕜 := ℝ) w (pY w)
  let σ : ASDAdjoint.Section E := fun p => T p (fun _ => Y p)
  have hσ : ASDAdjoint.SmoothSection E J σ := original_smooth_one_form_evaluated_on_global_vector E J T hT Y hY
  have hσread (w : Model 4) (hw : w ∈ U) : Fc w (yc w) =
      C.fiberIsometry ⟨w,hUOff hw⟩ (σ (ASDAdjoint.coverPoint ν C.chart ⟨w,hUOff hw⟩)) := by
    rw [original_one_tensor_curry_value]
    exact original_tensor_cover_pullback_value E C 1 T F hread f U hU hUOff hpoint
      ⟨w,hUOff hw⟩ hw (hf w hw) (hfi w hw) (fun _ => Y)
  have hd := actual_cover_connection_on_scalar_local_germ E J A D C B hB σ hσ
    (fun w => Fc w (yc w)) U hU hUOff hσread z hz (xc z.val)
  have hx := original_cover_tangent_on_pulled_back_field G ν C.chart f U hU hUOff hpoint
    z hz (hf z.val hz) (hfi z.val hz) X
  change ASDAdjoint.coverTangent ν C.chart z (xc z.val) = X (ASDAdjoint.coverPoint ν C.chart z) at hx
  rw [hx] at hd
  have he := original_native_one_form_derivative_evaluation E J g D.val T hT
    (ASDAdjoint.coverPoint ν C.chart z) X Y
    (hX.contMDiffAt.mdifferentiableAt (by simp)) (hY.contMDiffAt.mdifferentiableAt (by simp))
  have hc : Fc z.val (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
      (CovariantSobolev.leviCivitaFormula gc pY pX z.val)) =
      C.fiberIsometry z (T (ASDAdjoint.coverPoint ν C.chart z)
        (fun _ => CovariantSobolev.leviCivitaFormula g Y X (ASDAdjoint.coverPoint ν C.chart z))) := by
    rw [original_one_tensor_curry_value,hLC]
    exact original_tensor_cover_pullback_value E C 1 T F hread f U hU hUOff hpoint
      z hz (hf z.val hz) (hfi z.val hz) (fun _ => CovariantSobolev.leviCivitaFormula g Y X)
  have hFc : DifferentiableAt ℝ Fc z.val := by
    have hh : ContDiffOn ℝ ∞ Fc (ASDGeometry.uniformizingSource G ν C.chart) :=
      (continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hF
    exact (hh.contDiffAt (C.uniformizing_open.mem_nhds z.property.1)).differentiableAt (by simp)
  have hpY : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun w => (⟨w,pY w⟩ : TangentBundle (𝓡 4) (Model 4))) z.val :=
    hY.contMDiffAt.mpullback_vectorField_preimage (hf z.val hz) (hfi z.val hz) (by simp)
  have hy : DifferentiableAt ℝ yc z.val := by
    exact (contMDiffAt_vectorSpace_iff_contDiffAt.mp hpY).differentiableAt (by simp)
  change C.fiberIsometry z _ = fderiv ℝ Fc z.val (xc z.val) (yc z.val)+
    B z.val (xc z.val) (Fc z.val (yc z.val))-Fc z.val (originalCoverChristoffel gc z.val (xc z.val) (yc z.val))
  rw [he,map_sub,hd,← hc]
  exact original_model_one_form_covariant_cancellation gc Fc B pY pX z.val hFc hy

#print axioms original_one_form_covariant_pullback_formula
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_ONE_FORM_COVARIANT_DERIVATIVE_COVER_VALUE_LINK_NOT_PASS"
end ActualOneFormCovariantPullbackFormula

section SameRawSecondNativeTensorLift

set_option maxHeartbeats 300000 in
theorem original_pullback_coordinates_from_native_value
    {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M] (f : Model 4 → M) (q : Model 4)
    (hfi : (mfderiv (𝓡 4) (𝓡 4) f q).IsInvertible)
    (W : CovariantSobolev.VectorField (n := 4) (M := M)) (v : Model 4)
    (hv : W (f q) = mfderiv (𝓡 4) (𝓡 4) f q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm v)) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) q (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f W q) = v := by
  have hp : _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f W q =
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm v := hfi.inverse_apply_eq.mpr hv
  rw [hp,ContinuousLinearEquiv.apply_symm_apply]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- The same original Raw geometry and actual connection supply the
full-axis orbifold extension of the native derivative of an original
smooth one-form.  No analytic extension or derivative value is assumed. -/
theorem same_original_raw_one_form_covariant_derivative_orbifold
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 1)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ s : Completion.Surface disk, ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) 1 T) →
    ∀ s : Completion.Surface disk,
      ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) 2
        (fun q => AdjointFirstCovariantTensor.firstTensor S.bundle S.adjoint S.metricData.metric S.nativeAdjoint.val T hT q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T hT horb s
  obtain ⟨F,hF,hread,hdeck⟩ := horb s
  obtain ⟨B,hB⟩ := hS.coverConnection s
  obtain ⟨gc,hgc⟩ := same_original_raw_cover_levi_civita_data S hS s
  let Fc := fun w => continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel (F w)
  have hFc : ContDiffOn ℝ ∞ Fc (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) :=
    (continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hF
  obtain ⟨G2,hG2,hG2read⟩ := original_full_axis_second_covariant_model gc
    (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)
    (S.atlas.charts s).uniformizing_open Fc hFc B hB.1
  apply original_smooth_native_tensor_lift_is_orbifold S.bundle (S.atlas.charts s) 2 _ G2 hG2
  intro z v
  obtain ⟨e,U,hU,hz,hUOff,hUe,hpoint,hf,hfi,hmetric,hLC⟩ := hgc z
  have hpoint' (w : Model 4) (hw : w ∈ U) :
      e w = ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨w,hUOff hw⟩ :=
    hpoint ⟨w,hUOff hw⟩ hw
  obtain ⟨X,hX,hXval⟩ := original_global_smooth_vector_field_with_value
    (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
    (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v 0))
  obtain ⟨Y,hY,hYval⟩ := original_global_smooth_vector_field_with_value
    (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
    (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v 1))
  have hgerm : (Subtype.val ∘ e : Model 4 → Completion.Ambient disk) =ᶠ[𝓝 z.val]
      ASDGeometry.uniformizingMap S.completion ν (S.atlas.charts s).chart := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact congrArg Subtype.val (hpoint' w hw)
  have hcoords (W : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement S.completion))
      (a : Model 4)
      (ha : W (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) =
        ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z a) :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e W z.val) = a := by
    apply original_pullback_coordinates_from_native_value e z.val (hfi z.val hz) W a
    have hd := original_complement_cover_mfderiv_eq_native_coverTangent S.completion ν
      (S.atlas.charts s).chart z e (hf z.val hz) hgerm a
    have hb : @Eq (Model 4) (W (e z.val))
        (W (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) :=
      congrArg (fun p : ASDGeometry.Complement S.completion => (show Model 4 from W p)) (hpoint' z.val hz)
    exact hb.trans (ha.trans hd.symm)
  have hx := hcoords X (v 0) hXval
  have hy := hcoords Y (v 1) hYval
  have hformula := original_one_form_covariant_pullback_formula S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint (S.atlas.charts s) B hB T hT F hF hread gc e U hU hUOff
    hpoint' hf hfi z hz X Y hX hY
    (hLC z.val hz X Y (hX.contMDiffAt.mdifferentiableAt (by simp)) (hY.contMDiffAt.mdifferentiableAt (by simp)))
  dsimp only at hformula
  rw [hx,hy] at hformula
  have hv : ![X (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z),
      Y (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)] =
      (fun i : Fin 2 => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (v i)) := by
    funext i
    fin_cases i
    · exact hXval
    · exact hYval
  rw [hv] at hformula
  exact (hG2read z.val v).trans hformula.symm

#print axioms same_original_raw_one_form_covariant_derivative_orbifold
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_ONE_FORM_NATIVE_DERIVATIVE_FULL_AXIS_ORBIFOLD_TENSOR_NOT_PASS"
end SameRawSecondNativeTensorLift

section SameRawScalarSecondJetOrbifold

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- From the same original Raw and an original scalar orbifold tensor,
the literal second native jet extends smoothly through the full axis
and satisfies the original deck law in both covariant slots. -/
theorem same_original_raw_scalar_second_covariant_jet_orbifold
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 0)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ s : Completion.Surface disk, ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) 0 T) →
    ∀ s : Completion.Surface disk,
      ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) 2
        (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint T hT 2) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T hT horb
  let T1 := AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint T hT 1
  have hT1 : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T1 :=
    AdjointHigherCovariantJets.smoothJetTensor_smooth S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT 1
  have hfirst (s : Completion.Surface disk) :
      ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) 1 T1 := by
    obtain ⟨B,hB⟩ := hS.coverConnection s
    exact original_scalar_first_covariant_jet_orbifold S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint (S.atlas.charts s) B hB T hT (horb s)
  intro s
  change ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) 2
    (AdjointHigherCovariantJets.smoothJetTensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint T hT (1+1))
  rw [AdjointHigherCovariantJets.smoothJetTensor_succ]
  exact same_original_raw_one_form_covariant_derivative_orbifold S hS T1 hT1 hfirst s

#print axioms same_original_raw_scalar_second_covariant_jet_orbifold
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_SCALAR_NATIVE_SECOND_JET_FULL_AXIS_ORBIFOLD_NOT_PASS"
end SameRawScalarSecondJetOrbifold

section OriginalScalarTraceUnderActualCover
open PhysicalTangentMetric
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]
  {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 600000 in
/-- The original preferred scalar trace can be evaluated in any actual
orthonormal frame of the same native metric. -/
theorem original_metric_trace_equals_actual_orthonormal_frame
    (g : SmoothMetric (n := 4) M) (q : M)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace (𝓡 4) q) W)
    (V : Fin 4 → TangentSpace (𝓡 4) q)
    (hV : ∀ i j, g.tensor q (V i) (V j) = if i = j then 1 else 0) :
    (∑ i : Fin 4, T ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i]) =
      ∑ i : Fin 4, T ![V i,V i] := by
  classical
  let e := CFCMetricReadout.originalMetricONB g q
  let f : Fin 4 → PhysicalTangent g q := fun i => (PhysicalTangent.toNative g q).symm (V i)
  have hf : Orthonormal ℝ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    exact hV i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) :=
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank' (PhysicalTensorReadout.physical_finrank g q).symm).ge
  let b : OrthonormalBasis (Fin 4) ℝ (PhysicalTangent g q) := OrthonormalBasis.mk hf hsp
  let P := PhysicalTangent.physicalTensor g q T
  have heV (i : Fin 4) : (e i).val = CovariantSobolev.metricFrame g q i := by
    change (CFCMetricReadout.originalMetricONB g q i).val = _
    rw [congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i]
    rfl
  have hbV (i : Fin 4) : (b i).val = V i := by
    simp only [b,OrthonormalBasis.coe_mk]
    rfl
  have hl (i : Fin 4) : P ![e i,e i] =
      T ![CovariantSobolev.metricFrame g q i,CovariantSobolev.metricFrame g q i] := by
    change T (fun j : Fin 2 => (![e i,e i] j).val) = _
    apply congrArg T
    funext j
    fin_cases j <;> exact heV i
  have hr (i : Fin 4) : P ![b i,b i] = T ![V i,V i] := by
    change T (fun j : Fin 2 => (![b i,b i] j).val) = _
    apply congrArg T
    funext j
    fin_cases j <;> exact hbV i
  calc
    _ = ∑ i : Fin 4, P ![e i,e i] := Finset.sum_congr rfl (fun i hi => (hl i).symm)
    _ = ∑ i : Fin 4, P ![b i,b i] := bilinear_trace_independent_of_orthonormal_basis P.toMultilinearMap e b
    _ = _ := Finset.sum_congr rfl (fun i hi => hr i)

#print axioms original_metric_trace_equals_actual_orthonormal_frame
run_cmd Lean.logInfo "AGY30:ORIGINAL_SCALAR_METRIC_TRACE_IN_ANY_ACTUAL_ORTHONORMAL_FRAME_NOT_PASS"
end OriginalScalarTraceUnderActualCover

section SmoothFullAxisMetricTraceModel

set_option maxHeartbeats 300000 in
theorem original_full_cover_metric_frame_smooth
    (g : SmoothMetric (n := 4) (Model 4)) (i : Fin 4) :
    ContDiff ℝ ∞ (fun z => NormedSpace.fromTangentSpace (𝕜 := ℝ) z
      (LocalMetricFrame.frameField g (0 : Model 4) i z)) := by
  have hh : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun z => (⟨z,LocalMetricFrame.frameField g (0 : Model 4) i z⟩ : TangentBundle (𝓡 4) (Model 4))) := by
    apply contMDiffOn_univ.mp
    simpa [extChartAt_model_space_eq_id] using LocalMetricFrame.frameField_contMDiffOn g (0 : Model 4) i
  exact contMDiff_vectorSpace_iff_contDiff.mp hh

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
theorem original_smooth_two_tensor_diagonal_evaluation
    (U : Set (Model 4))
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel)
    (hF : ContDiffOn ℝ ∞ F U) (v : Model 4 → Model 4) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiffOn ℝ ∞ (fun z => F z ![v z,v z]) U := by
  letI : NormedAddCommGroup ASDAdjoint.AdjointModel := inferInstance
  letI : NormedSpace ℝ ASDAdjoint.AdjointModel := inferInstance
  let C2 := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Model 4)
    ASDAdjoint.AdjointModel).toContinuousLinearEquiv.toContinuousLinearMap
  let C1 := (continuousMultilinearCurryFin1 ℝ (Model 4)
    ASDAdjoint.AdjointModel).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiffOn ℝ ∞ (fun z => C2 (F z)) U := C2.contDiff.comp_contDiffOn hF
  have hA : ContDiffOn ℝ ∞ (fun z => C2 (F z) (v z)) U := hL.clm_apply hv
  have hR : ContDiffOn ℝ ∞ (fun z => C1 (C2 (F z) (v z))) U := C1.contDiff.comp_contDiffOn hA
  have he := hR.clm_apply hv
  convert he using 1
  funext z
  change F z ![v z,v z] =
    continuousMultilinearCurryFin1 ℝ (Model 4) ASDAdjoint.AdjointModel
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel (F z) (v z)) (v z)
  rw [original_one_tensor_curry_value,continuousMultilinearCurryLeftEquiv_apply]
  apply congrArg (F z)
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 600000 in
/-- The trace model uses a smooth orthonormal frame of the constructed
full-axis metric, so its coefficients remain smooth at the axis. -/
theorem original_full_axis_metric_trace_model_smooth
    (g : SmoothMetric (n := 4) (Model 4)) (U : Set (Model 4))
    (F : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4) ASDAdjoint.AdjointModel)
    (hF : ContDiffOn ℝ ∞ F U) :
    ContDiffOn ℝ ∞ (fun z => -(∑ i : Fin 4, F z
      ![NormedSpace.fromTangentSpace (𝕜 := ℝ) z (LocalMetricFrame.frameField g (0 : Model 4) i z),
        NormedSpace.fromTangentSpace (𝕜 := ℝ) z (LocalMetricFrame.frameField g (0 : Model 4) i z)])) U := by
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro i hi
  exact original_smooth_two_tensor_diagonal_evaluation U F hF _
    (original_full_cover_metric_frame_smooth g i).contDiffOn

#print axioms original_full_axis_metric_trace_model_smooth
run_cmd Lean.logInfo "AGY30:SAME_FULL_AXIS_SMOOTH_METRIC_TRACE_MODEL_NOT_PASS"
end SmoothFullAxisMetricTraceModel

section SameRawActualScalarMetricTraceOrbifold

def originalScalarMetricTrace
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (g : ASDGeometry.Metric G) (T : ASDAdjoint.CovariantTensor E 2), ASDAdjoint.CovariantTensor E 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro g T
  exact fun p => ContinuousMultilinearMap.constOfIsEmpty ℝ
    (fun _ : Fin 0 => TangentSpace (𝓡 4) p)
    (-(∑ i : Fin 4, T p ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i]))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- Contracting an actual original orbifold two-tensor with the same
original metric gives an original scalar orbifold tensor.  Its lift is
the smooth trace in the constructed full-axis metric. -/
theorem same_original_raw_scalar_metric_trace_orbifold
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 2),
      (∀ s : Completion.Surface disk, ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) 2 T) →
    ∀ s : Completion.Surface disk,
      ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) 0
        (originalScalarMetricTrace S.bundle S.metricData.metric T) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro T horb s
  obtain ⟨F,hF,hread,hdeck⟩ := horb s
  obtain ⟨gc,hgc⟩ := same_original_raw_atlas_has_smooth_cover_metric S hS s
  let b := fun (i : Fin 4) (w : Model 4) => NormedSpace.fromTangentSpace (𝕜 := ℝ) w
    (LocalMetricFrame.frameField gc (0 : Model 4) i w)
  let f := fun w => -(∑ i : Fin 4, F w ![b i w,b i w])
  have hf : ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) :=
    original_full_axis_metric_trace_model_smooth gc _ F hF
  let C0 := (continuousMultilinearCurryFin0 ℝ (Model 4) ASDAdjoint.AdjointModel).symm.toContinuousLinearEquiv.toContinuousLinearMap
  apply original_smooth_native_tensor_lift_is_orbifold S.bundle (S.atlas.charts s) 0 _
    (fun w => C0 (f w)) (C0.contDiff.comp_contDiffOn hf)
  intro z v
  let V : Fin 4 → TangentSpace (𝓡 4) (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) :=
    fun i => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (b i z.val)
  have hV (i j : Fin 4) : S.metricData.metric.tensor (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
      (V i) (V j) = if i = j then 1 else 0 := by
    rw [hgc z]
    simp only [b,ContinuousLinearEquiv.symm_apply_apply]
    exact LocalMetricFrame.frameField_pair gc (0 : Model 4) z.val
      (by simp [extChartAt_model_space_eq_id]) i j
  have htrace := original_metric_trace_equals_actual_orthonormal_frame S.metricData.metric
    (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) (T _) V hV
  change f z.val = (S.atlas.charts s).fiberIsometry z
    (-(∑ i : Fin 4, T (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
      ![CovariantSobolev.metricFrame S.metricData.metric (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) i,
        CovariantSobolev.metricFrame S.metricData.metric (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) i]))
  rw [htrace,map_neg,map_sum]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i hi
  have hh := hread z ![b i z.val,b i z.val]
  have he : (fun j : Fin 2 => ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z (![b i z.val,b i z.val] j)) =
      ![V i,V i] := by
    funext j
    fin_cases j <;> rfl
  rw [he] at hh
  exact hh

#print axioms same_original_raw_scalar_metric_trace_orbifold
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_NATIVE_METRIC_TRACE_FULL_AXIS_ORBIFOLD_TENSOR_NOT_PASS"
end SameRawActualScalarMetricTraceOrbifold

section SameRawLiteralScalarDeltaOrbifold

set_option maxHeartbeats 600000 in
theorem original_scalar_native_delta_core_eq_metric_trace
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A)
      (c : ASDAdjoint.CovariantTensor E 0)
      (hc : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel c),
      scalarNativeDeltaCore E J g A D c = originalScalarMetricTrace E g
        (AdjointHigherCovariantJets.smoothJetTensor E J g A D c hc 2) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D c hc
  funext p
  apply ContinuousMultilinearMap.ext
  intro v
  change -(∑ j : Fin 4, ∑ k : Fin 4, (CovariantSobolev.metricGram g p)⁻¹ j k •
      CovariantSobolev.jetAt ASDAdjoint.AdjointModel g D.val c 2 p
        ![CovariantSobolev.tangentFrame p j,CovariantSobolev.tangentFrame p k]) =
    -(∑ i : Fin 4, AdjointHigherCovariantJets.smoothJetTensor E J g A D c hc 2 p
      ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i])
  rw [← original_scalar_second_jet_trace E J g A D c hc p]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i hi
  exact (congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D c hc 2 p) _).symm

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The literal original negative inverse-Gram contraction of the native
second scalar jet is an original smooth orbifold zero-tensor. -/
theorem same_original_raw_literal_scalar_delta_orbifold
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 0)
      (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T),
      (∀ s : Completion.Surface disk, ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) 0 T) →
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel
        (scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint T) ∧
      ∀ s : Completion.Surface disk,
        ASDAdjoint.OrbifoldSmoothTensorInChart S.bundle (S.atlas.charts s) 0
          (scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint T) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro T hT horb
  refine ⟨original_scalar_native_delta_core_smooth S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint T hT,?_⟩
  rw [original_scalar_native_delta_core_eq_metric_trace S.bundle S.adjoint S.metricData.metric
    S.reference.val.val S.nativeAdjoint T hT]
  exact same_original_raw_scalar_metric_trace_orbifold S hS _
    (same_original_raw_scalar_second_covariant_jet_orbifold S hS T hT horb)

#print axioms same_original_raw_literal_scalar_delta_orbifold
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_LITERAL_SCALAR_DELTA_SMOOTH_AND_FULL_AXIS_ORBIFOLD_CORE_PROPERTY_NOT_PASS"
end SameRawLiteralScalarDeltaOrbifold

section SameOriginalScalarDeltaCoreMembership

set_option maxHeartbeats 300000 in
theorem original_zero_weighted_jet_eq_weighted_tensor
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D : ASDAdjoint.NativeAdjointConnection E J A) (T : ASDAdjoint.CovariantTensor E 0),
      CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g D.val ASDDomains.coefficientBasis (fun _ => 1) T 0 =
        CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g ASDDomains.coefficientBasis (fun _ => 1) T := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro g A D T
  funext p
  apply PiLp.ext
  intro idx
  simp only [CovariantSobolev.weightedJet,CovariantWeakSobolev.weightedTensor,
    CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,FiberBundle.extend_apply_self]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 600000 in
/-- The literal scalar Laplacian sends every original scalar core of
order at least two into the same original order-zero scalar core.
Its finite norm comes from its actual second-jet trace. -/
theorem same_original_raw_scalar_delta_is_original_zero_order_core
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (k : ℕ), 2 ≤ k →
    ∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 k,
      ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 0,
        b.val.val = scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint a.val.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro k hk a
  let Δa := scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint a.val.val
  obtain ⟨hsmooth,horb⟩ := same_original_raw_literal_scalar_delta_orbifold S hS a.val.val a.val.property.1 a.property
  refine ⟨⟨⟨Δa,hsmooth,?_⟩,horb⟩,rfl⟩
  intro j
  have hj : j = 0 := Fin.ext (by have h := j.isLt; omega)
  subst j
  have hm := (scalarSecondJetTrace ASDDomains.coefficientDimension).comp_memLp'
    (a.val.property.2 ⟨2,by omega⟩)
  have he : CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) Δa 0 =
      (scalarSecondJetTrace ASDDomains.coefficientDimension) ∘
        CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) a.val.val 2 := by
    rw [original_zero_weighted_jet_eq_weighted_tensor S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint Δa]
    funext p
    exact (original_scalar_delta_core_trace_readout S.bundle S.adjoint S.metricData.metric
      S.reference.val.val S.nativeAdjoint a.val.val a.val.property.1 p).symm
  exact (congrArg (fun f => MemLp f 2 S.measure) he).mpr hm

#print axioms same_original_raw_scalar_delta_is_original_zero_order_core
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_SCALAR_DELTA_MAPS_ACTUAL_ORIGINAL_H2_CORE_TO_ORIGINAL_ORDER_ZERO_CORE_NOT_PASS"
end SameOriginalScalarDeltaCoreMembership

section SameOriginalReferenceScalarTarget

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
/-- The reference scalar trace lands in the same supplied original
order-zero carrier.  Range membership is proved on actual original
cores, then extended by density and the proved closed coefficient range. -/
theorem same_original_reference_scalar_delta_bounded_into_original_target
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle;
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _;
    ∀ (X Y : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
      (encX : X ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 2)
      (encY : Y ≃ₜ ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 0)
      (readX : X → ASDAdjoint.CovariantTensor S.bundle 0)
      (readY : Y → ASDAdjoint.CovariantTensor S.bundle 0),
      (∀ p, S.weight p ≠ 0) →
      (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 2 S.weight (encX x) (readX x)) →
      (∀ y, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 0 S.weight (encY y) (readY y)) →
      (∀ x y (c : ℝ), readX (x+c•y) = readX x+c•readX y) →
      (∀ x y (c : ℝ), readY (x+c•y) = readY x+c•readY y) →
    ∃ N0 : X →L[ℝ] Y,
      (∀ x, ASDDomains.zeroJet S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 0 (encY (N0 x)) =
        (scalarSecondJetTrace ASDDomains.coefficientDimension).compLpL 2 S.measure ((encX x).val ⟨2,by decide⟩)) ∧
      (∀ a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 2,
        ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 0 0,
          b.val.val = scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint a.val.val ∧
          N0 (encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 0 2 a)) =
            encY.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
              S.reference.val.val S.nativeAdjoint 0 0 b)) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  intro X Y _ _ _ _ _ encX encY readX readY hw hPhysX hPhysY hlinX hlinY
  obtain ⟨N,hNcoord,hNcore⟩ := original_reference_scalar_delta_bounded_extension S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint hS.volume S.weight hw X encX readX hPhysX hlinX
  obtain ⟨Z,W,dual,hZi,hZclosed,hZval,hW,hdual,hWnorm⟩ :=
    original_zero_order_carrier_has_coefficient_dual S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint hS.volume 0 S.weight hw Y encY readY hPhysY hlinY
  have hcore (a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 2) :
      ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 0,
        b.val.val = scalarNativeDeltaCore S.bundle S.adjoint S.metricData.metric S.reference.val.val S.nativeAdjoint a.val.val ∧
        N (encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
          S.reference.val.val S.nativeAdjoint 0 2 a)) =
          Z (encY.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 0 0 b)) := by
    obtain ⟨b,hb⟩ := same_original_raw_scalar_delta_is_original_zero_order_core S hS 2 (by decide) a
    refine ⟨b,hb,?_⟩
    apply Lp.ext
    have hbcoef : (fun p => Z (encY.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 0 b)) p) =ᵐ[S.measure]
        CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel S.metricData.metric
          ASDDomains.coefficientBasis (fun _ => 1) b.val.val := by
      rw [hZval,encY.apply_symm_apply]
      change (fun p => ((b.val.property.2 (0 : Fin 1)).toLp
        (CovariantSobolev.weightedJet ASDAdjoint.AdjointModel S.metricData.metric S.nativeAdjoint.val
          ASDDomains.coefficientBasis (fun _ => 1) b.val.val 0)) p) =ᵐ[S.measure] _
      exact ((b.val.property.2 (0 : Fin 1)).coeFn_toLp).trans (Filter.Eventually.of_forall
        (fun p => congrFun (original_zero_weighted_jet_eq_weighted_tensor S.bundle S.adjoint S.metricData.metric
          S.reference.val.val S.nativeAdjoint b.val.val) p))
    rw [hb] at hbcoef
    exact (hNcore a).1.trans hbcoef.symm
  have hNrange (x : X) : N x ∈ Set.range Z := by
    have hd := original_core_dense_in_carrier S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 2 X encX
    have hc : IsClosed {x : X | N x ∈ Set.range Z} := hZclosed.preimage N.continuous
    apply closure_minimal (s := Set.range (fun a : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas
        S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 0 2 =>
          encX.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
            S.reference.val.val S.nativeAdjoint 0 2 a))) ?_ hc (hd x)
    rintro y ⟨a,rfl⟩
    obtain ⟨b,hb,he⟩ := hcore a
    exact ⟨encY.symm (ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 0 b),he.symm⟩
  let N0 := W.comp N
  have hN0 (x : X) : Z (N0 x) = N x := by
    obtain ⟨y,hy⟩ := hNrange x
    change Z (W (N x)) = N x
    rw [← hy]
    exact congrArg Z (DFunLike.congr_fun hW y)
  refine ⟨N0,fun x => (hZval (N0 x)).symm.trans ((hN0 x).trans (hNcoord x)),?_⟩
  intro a
  obtain ⟨b,hb,he⟩ := hcore a
  refine ⟨b,hb,hZi ?_⟩
  rw [hN0]
  exact he

#print axioms same_original_reference_scalar_delta_bounded_into_original_target
run_cmd Lean.logInfo "AGY30:ACTUAL_REFERENCE_SCALAR_DELTA_BOUNDED_INTO_SAME_ORIGINAL_Y_NOT_PASS"
end SameOriginalReferenceScalarTarget

section NativeScalarDirectionalWeightDerivatives
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

set_option maxHeartbeats 300000 in
/-- The scalar directional coefficient in the native weight product
rule is smooth for the actual scalar and actual smooth native field. -/
theorem original_native_scalar_directional_derivative_smooth
    (φ : M → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (Y : CovariantSobolev.VectorField (n := 4) (M := M))
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) M))) :
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => mvfderiv (𝓡 4) φ p (Y p)) := by
  letI : IsManifold (𝓡 4) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have ht : ContMDiff (𝓡 4).tangent 𝓘(ℝ,ℝ).tangent ∞ (tangentMap (𝓡 4) 𝓘(ℝ,ℝ) φ) :=
    hφ.contMDiff_tangentMap (by simp)
  have hh := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ) (n := ∞)).comp (ht.comp hY)
  exact hh

#print axioms original_native_scalar_directional_derivative_smooth
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_DIRECTIONAL_WEIGHT_COEFFICIENT_SMOOTH_NOT_PASS"
end NativeScalarDirectionalWeightDerivatives

section ActualNativeSecondScalarWeightRule

set_option maxHeartbeats 300000 in
theorem original_native_scalar_covariant_directional_section_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
      ASDAdjoint.SmoothSection E J (fun p => D.val (fun q => T q 0) p (Y p)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro T hT Y hY
  let T1 := AdjointHigherCovariantJets.smoothJetTensor E J g A D T hT 1
  have hT1 := AdjointHigherCovariantJets.smoothJetTensor_smooth E J g A D T hT 1
  have hs := original_smooth_one_form_evaluated_on_global_vector E J T1 hT1 Y hY
  have he : (fun p => T1 p (fun _ => Y p)) = (fun p => D.val (fun q => T q 0) p (Y p)) := by
    funext p
    rw [congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g A D T hT 1 p) _,
      actual_scalar_first_jet_is_native_derivative E J g A D]
  exact (congrArg (fun s : ASDAdjoint.Section E => ASDAdjoint.SmoothSection E J s) he).mp hs

set_option maxHeartbeats 600000 in
/-- Exact native second scalar weight product rule, before taking the
same metric trace.  The LC correction and both mixed first derivatives
are retained; no bound or comparison connection is assumed. -/
theorem actual_native_second_scalar_weight_product_rule
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : ASDSectors.FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E)
    (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D : ASDAdjoint.NativeAdjointConnection E J A) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ (φ : ASDGeometry.Complement G → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    ∀ (X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) →
    ∀ p : ASDGeometry.Complement G,
      D.val (fun q => D.val (fun z => φ z • T z 0) q (Y q)) p (X p)-
        D.val (fun z => φ z • T z 0) p (CovariantSobolev.leviCivitaFormula g Y X p) =
      φ p • (D.val (fun q => D.val (fun z => T z 0) q (Y q)) p (X p)-
        D.val (fun z => T z 0) p (CovariantSobolev.leviCivitaFormula g Y X p))+
      mvfderiv (𝓡 4) φ p (X p) • D.val (fun z => T z 0) p (Y p)+
      mvfderiv (𝓡 4) φ p (Y p) • D.val (fun z => T z 0) p (X p)+
      (mvfderiv (𝓡 4) (fun q => mvfderiv (𝓡 4) φ q (Y q)) p (X p)-
        mvfderiv (𝓡 4) φ p (CovariantSobolev.leviCivitaFormula g Y X p)) • T p 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro φ hφ T hT X Y hY p
  let σ : ASDAdjoint.Section E := fun q => T q 0
  let σY : ASDAdjoint.Section E := fun q => D.val σ q (Y q)
  let ψY : ASDGeometry.Complement G → ℝ := fun q => mvfderiv (𝓡 4) φ q (Y q)
  have hσ := original_smooth_scalar_tensor_section E J T hT
  have hσY := original_native_scalar_covariant_directional_section_smooth E J g A D T hT Y hY
  have hψY := original_native_scalar_directional_derivative_smooth φ hφ Y hY
  have hA : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun q => (⟨q,φ q • σY q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) :=
    hφ.smul_section hσY
  have hB : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDAdjoint.AdjointModel)) ∞
      (fun q => (⟨q,ψY q • σ q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) :=
    hψY.smul_section hσ
  have he : (fun q => D.val (fun z => φ z • σ z) q (Y q)) =
      (fun q => φ q • σY q)+(fun q => ψY q • σ q) := by
    funext q
    exact actual_native_scalar_weight_leibniz E J A D φ hφ σ hσ q (Y q)
  have hd := D.val.isCovariantDerivativeOnUniv.add (x := p)
    (hA.contMDiffAt.mdifferentiableAt (by simp)) (hB.contMDiffAt.mdifferentiableAt (by simp))
  have hdx := congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] ASDAdjoint.Fiber E p => L (X p)) hd
  simp only [ContinuousLinearMap.add_apply] at hdx
  change D.val (fun q => D.val (fun z => φ z • σ z) q (Y q)) p (X p)-
    D.val (fun z => φ z • σ z) p (CovariantSobolev.leviCivitaFormula g Y X p) = _
  rw [he,hdx,actual_native_scalar_weight_leibniz E J A D φ hφ σY hσY,
    actual_native_scalar_weight_leibniz E J A D ψY hψY σ hσ,
    actual_native_scalar_weight_leibniz E J A D φ hφ σ hσ]
  simp only [smul_sub,sub_smul]
  dsimp only [σ,σY,ψY]
  simp only [mvfderiv,ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe]
  abel

#print axioms actual_native_second_scalar_weight_product_rule
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_SECOND_SCALAR_WEIGHT_LEIBNIZ_WITH_SAME_LC_CORRECTION_NOT_PASS"
end ActualNativeSecondScalarWeightRule

section ActualNativeScalarHessianPullback
variable {M : Type u} {N : Type v}
  [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓡 4) ∞ M]
  [TopologicalSpace N] [ChartedSpace (Model 4) N] [IsManifold (𝓡 4) ∞ N]

set_option maxHeartbeats 600000 in
/-- The scalar Hessian coefficient in the weight commutator is natural
under the same actual local metric pullback, with the native LC term. -/
theorem original_native_scalar_hessian_pullback
    (gM : SmoothMetric (n := 4) M) (gN : SmoothMetric (n := 4) N)
    (f : M → N) (U : Set M) (hU : IsOpen U) (q : M) (hq : q ∈ U)
    (hf : ∀ p ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f p)
    (hfi : ∀ p ∈ U, (mfderiv (𝓡 4) (𝓡 4) f p).IsInvertible)
    (hmetric : ∀ p ∈ U, ∀ u v : TangentSpace (𝓡 4) p,
      gM.tensor p u v = gN.tensor (f p) (mfderiv (𝓡 4) (𝓡 4) f p u)
        (mfderiv (𝓡 4) (𝓡 4) f p v))
    (φ : N → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (X Y : CovariantSobolev.VectorField (n := 4) (M := N))
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) N)))
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) N))) :
    let pX := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X
    let pY := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y
    mvfderiv (𝓡 4) (fun p => mvfderiv (𝓡 4) (φ ∘ f) p (pY p)) q (pX q)-
      mvfderiv (𝓡 4) (φ ∘ f) q (CovariantSobolev.leviCivitaFormula gM pY pX q) =
    mvfderiv (𝓡 4) (fun p => mvfderiv (𝓡 4) φ p (Y p)) (f q) (X (f q))-
      mvfderiv (𝓡 4) φ (f q) (CovariantSobolev.leviCivitaFormula gN Y X (f q)) := by
  let pX := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X
  let pY := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y
  let ψ : N → ℝ := fun p => mvfderiv (𝓡 4) φ p (Y p)
  have hψ := original_native_scalar_directional_derivative_smooth φ hφ Y hY
  have he : (fun p => mvfderiv (𝓡 4) (φ ∘ f) p (pY p)) =ᶠ[𝓝 q] ψ ∘ f := by
    filter_upwards [hU.mem_nhds hq] with p hp
    exact original_scalar_directional_derivative_pullback f p ((hf p hp).mdifferentiableAt (by simp))
      (hfi p hp) φ (hφ.contMDiffAt.mdifferentiableAt (by simp)) Y
  have hLC := original_native_levi_civita_pullback gM gN f U hU q hq (hf q hq) hfi hmetric X Y
    (hX.contMDiffAt.mdifferentiableAt (by simp)) (hY.contMDiffAt.mdifferentiableAt (by simp))
  change mvfderiv (𝓡 4) (fun p => mvfderiv (𝓡 4) (φ ∘ f) p (pY p)) q (pX q)-
    mvfderiv (𝓡 4) (φ ∘ f) q (CovariantSobolev.leviCivitaFormula gM pY pX q) = _
  rw [original_mvfderiv_eq_of_scalar_germ he,hLC]
  rw [original_scalar_directional_derivative_pullback f q ((hf q hq).mdifferentiableAt (by simp))
      (hfi q hq) ψ (hψ.contMDiffAt.mdifferentiableAt (by simp)) X,
    original_scalar_directional_derivative_pullback f q ((hf q hq).mdifferentiableAt (by simp))
      (hfi q hq) φ (hφ.contMDiffAt.mdifferentiableAt (by simp)) (CovariantSobolev.leviCivitaFormula gN Y X)]

#print axioms original_native_scalar_hessian_pullback
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_SCALAR_WEIGHT_HESSIAN_SAME_METRIC_PULLBACK_NOT_PASS"
end ActualNativeScalarHessianPullback

section ActualScalarWeightHessianCoverCoordinates

set_option maxHeartbeats 300000 in
/-- In the constructed full-axis metric the same native scalar Hessian
is exactly the ordinary second derivative minus the actual Christoffel
contraction.  Derivatives of the testing field cancel. -/
theorem original_model_scalar_hessian_coordinates
    (g : SmoothMetric (n := 4) (Model 4)) (φ : Model 4 → ℝ)
    (X Y : CovariantSobolev.VectorField (n := 4) (M := Model 4)) (q : Model 4)
    (hφ : DifferentiableAt ℝ (fderiv ℝ φ) q)
    (hY : DifferentiableAt ℝ (fun z => NormedSpace.fromTangentSpace (𝕜 := ℝ) z (Y z)) q) :
    mvfderiv (𝓡 4) (fun z => mvfderiv (𝓡 4) φ z (Y z)) q (X q)-
      mvfderiv (𝓡 4) φ q (CovariantSobolev.leviCivitaFormula g Y X q) =
    fderiv ℝ (fderiv ℝ φ) q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (X q))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (Y q))-
      fderiv ℝ φ q (originalCoverChristoffel g q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (X q))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (Y q))) := by
  simp only [mvfderiv_eq_fderiv,ContinuousLinearMap.comp_apply]
  change fderiv ℝ (fun z => fderiv ℝ φ z (NormedSpace.fromTangentSpace (𝕜 := ℝ) z (Y z))) q
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (X q))-
    fderiv ℝ φ q (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (CovariantSobolev.leviCivitaFormula g Y X q)) = _
  rw [fderiv_clm_apply hφ hY,original_model_levi_civita_derivative_add_christoffel]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,map_add]
  ring

#print axioms original_model_scalar_hessian_coordinates
run_cmd Lean.logInfo "AGY30:ACTUAL_SCALAR_WEIGHT_HESSIAN_FULL_AXIS_COORDINATE_VALUES_NOT_PASS"
end ActualScalarWeightHessianCoverCoordinates

section FullAxisNormalizedWeightHessianBounds

def originalRealCoverScalarHessian (g : SmoothMetric (n := 4) (Model 4))
    (φ : Model 4 → ℝ) (z : Model 4) : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ φ) z-
    (ContinuousLinearMap.compL ℝ (Model 4) (Model 4) ℝ (fderiv ℝ φ z)).comp
      (originalCoverChristoffelLinear g z)

theorem original_real_cover_scalar_hessian_value
    (g : SmoothMetric (n := 4) (Model 4)) (φ : Model 4 → ℝ) (z u v : Model 4) :
    originalRealCoverScalarHessian g φ z u v =
      fderiv ℝ (fderiv ℝ φ) z u v-fderiv ℝ φ z (originalCoverChristoffel g z u v) := by
  change fderiv ℝ (fderiv ℝ φ) z u v-fderiv ℝ φ z (originalCoverChristoffelLinear g z u v) = _
  rw [original_cover_christoffel_linear_value]

set_option maxHeartbeats 300000 in
theorem original_full_axis_real_scalar_hessian_smooth
    (g : SmoothMetric (n := 4) (Model 4)) (U : Set (Model 4)) (hU : IsOpen U)
    (φ : Model 4 → ℝ) (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ ∞ (originalRealCoverScalarHessian g φ) U := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ φ) U := hφ.fderiv_of_isOpen (m := ∞) hU (by simp)
  have hdd : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ φ)) U := hd.fderiv_of_isOpen (m := ∞) hU (by simp)
  have hΓ : ContDiffOn ℝ ∞
      (fun z => (ContinuousLinearMap.compL ℝ (Model 4) (Model 4) ℝ (fderiv ℝ φ z)).comp
        (originalCoverChristoffelLinear g z)) U := by
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v
    exact hd.clm_apply (((original_cover_christoffel_linear_smooth g).contDiffOn.clm_apply
      contDiffOn_const).clm_apply contDiffOn_const)
  exact hdd.sub hΓ

set_option maxHeartbeats 300000 in
/-- On every actual compact full-axis source subset, the normalized
weight Hessian has a finite bilinear bound for the same positive weight
and constructed metric, including all points on the axis. -/
theorem original_full_axis_normalized_weight_hessian_compact_bound
    (g : SmoothMetric (n := 4) (Model 4)) (U K : Set (Model 4)) (hU : IsOpen U)
    (φ : Model 4 → ℝ) (hφ : ContDiffOn ℝ ∞ φ U) (hp : ∀ z ∈ U, 0 < φ z)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ u v : Model 4,
      ‖(φ z)⁻¹ * originalRealCoverScalarHessian g φ z u v‖ ≤ C*‖u‖*‖v‖ := by
  letI : NormedAddCommGroup (Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) := inferInstance
  letI : NormedSpace ℝ (Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ) := inferInstance
  let H : Model 4 → Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ := fun z => (φ z)⁻¹ • originalRealCoverScalarHessian g φ z
  have hH : ContDiffOn ℝ ∞ H U := (hφ.inv (fun z hz => (hp z hz).ne')).smul
    (original_full_axis_real_scalar_hessian_smooth g U hU φ hφ)
  have hc : ContinuousOn (fun z => ‖H z‖) U := hH.continuousOn.norm
  obtain ⟨B,hB⟩ := hK.bddAbove_image (hc.mono hKU)
  refine ⟨max B 0+1,by positivity,?_⟩
  intro z hz u v
  have hbound : ‖H z‖ ≤ max B 0+1 := (hB ⟨z,hz,rfl⟩).trans (by have := le_max_left B 0; linarith)
  change ‖H z u v‖ ≤ (max B 0+1)*‖u‖*‖v‖
  calc
    _ ≤ ‖H z u‖*‖v‖ := (H z u).le_opNorm v
    _ ≤ (‖H z‖*‖u‖)*‖v‖ := mul_le_mul_of_nonneg_right ((H z).le_opNorm u) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)) (norm_nonneg _)

#print axioms original_full_axis_normalized_weight_hessian_compact_bound
run_cmd Lean.logInfo "AGY30:SAME_POSITIVE_FULL_AXIS_WEIGHT_NATIVE_HESSIAN_COMPACT_SOURCE_OPERATOR_BOUND_NOT_PASS"
end FullAxisNormalizedWeightHessianBounds

section NativeScalarHessianGermValues
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

set_option maxHeartbeats 300000 in
/-- The two scalar derivatives and the actual LC correction depend on
the same genuine scalar germ.  This permits reading a supplied smooth
full-axis representative on an actual open punctured neighborhood. -/
theorem original_native_scalar_hessian_eq_of_local_values
    (g : SmoothMetric (n := 4) M) (φ ψ : M → ℝ) (U : Set M) (hU : IsOpen U)
    (hval : EqOn φ ψ U) (q : M) (hq : q ∈ U)
    (X Y : CovariantSobolev.VectorField (n := 4) (M := M)) :
    mvfderiv (𝓡 4) (fun p => mvfderiv (𝓡 4) φ p (Y p)) q (X q)-
      mvfderiv (𝓡 4) φ q (CovariantSobolev.leviCivitaFormula g Y X q) =
    mvfderiv (𝓡 4) (fun p => mvfderiv (𝓡 4) ψ p (Y p)) q (X q)-
      mvfderiv (𝓡 4) ψ q (CovariantSobolev.leviCivitaFormula g Y X q) := by
  have he (p : M) (hp : p ∈ U) : φ =ᶠ[𝓝 p] ψ := by
    filter_upwards [hU.mem_nhds hp] with z hz
    exact hval hz
  have hd : (fun p => mvfderiv (𝓡 4) φ p (Y p)) =ᶠ[𝓝 q]
      (fun p => mvfderiv (𝓡 4) ψ p (Y p)) := by
    filter_upwards [hU.mem_nhds hq] with p hp
    exact DFunLike.congr_fun (original_mvfderiv_eq_of_scalar_germ (he p hp)) (Y p)
  rw [original_mvfderiv_eq_of_scalar_germ hd,original_mvfderiv_eq_of_scalar_germ (he q hq)]

#print axioms original_native_scalar_hessian_eq_of_local_values
run_cmd Lean.logInfo "AGY30:ACTUAL_SCALAR_WEIGHT_HESSIAN_DEPENDS_ON_SAME_LOCAL_SCALAR_VALUES_NOT_PASS"
end NativeScalarHessianGermValues

section ScalarHessianActualFullAxisRead
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (Model 4) N]
  [IsManifold (𝓡 4) ∞ N]

set_option maxHeartbeats 600000 in
/-- The actual native scalar Hessian reads the very same supplied
full-axis representative through an actual local metric cover. -/
theorem original_scalar_hessian_read_in_actual_smooth_cover
    (gc : SmoothMetric (n := 4) (Model 4)) (gN : SmoothMetric (n := 4) N)
    (f : Model 4 → N) (U : Set (Model 4)) (hU : IsOpen U) (q : Model 4) (hq : q ∈ U)
    (hf : ∀ p ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ f p)
    (hfi : ∀ p ∈ U, (mfderiv (𝓡 4) (𝓡 4) f p).IsInvertible)
    (hmetric : ∀ p ∈ U, ∀ u v : TangentSpace (𝓡 4) p,
      gc.tensor p u v = gN.tensor (f p) (mfderiv (𝓡 4) (𝓡 4) f p u)
        (mfderiv (𝓡 4) (𝓡 4) f p v))
    (φ : N → ℝ) (hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ)
    (Ω : Set (Model 4)) (hΩ : IsOpen Ω) (F : Model 4 → ℝ) (hF : ContDiffOn ℝ ∞ F Ω)
    (hUΩ : U ⊆ Ω) (hval : EqOn (φ ∘ f) F U)
    (X Y : CovariantSobolev.VectorField (n := 4) (M := N))
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) N)))
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) N))) :
    mvfderiv (𝓡 4) (fun p => mvfderiv (𝓡 4) φ p (Y p)) (f q) (X (f q))-
      mvfderiv (𝓡 4) φ (f q) (CovariantSobolev.leviCivitaFormula gN Y X (f q)) =
    originalRealCoverScalarHessian gc F q
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X q))
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) q (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y q)) := by
  let pX := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f X
  let pY := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) f Y
  have hpY : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,pY p⟩ : TangentBundle (𝓡 4) (Model 4))) q :=
    hY.contMDiffAt.mpullback_vectorField_preimage (hf q hq) (hfi q hq) (by simp)
  have hy : DifferentiableAt ℝ (fun p => NormedSpace.fromTangentSpace (𝕜 := ℝ) p (pY p)) q :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mp hpY).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) q :=
    ((hF.fderiv_of_isOpen (m := ∞) hΩ (by simp)).contDiffAt
      (hΩ.mem_nhds (hUΩ hq))).differentiableAt (by simp)
  have hpull := original_native_scalar_hessian_pullback gc gN f U hU q hq hf hfi hmetric φ hφ X Y hX hY
  have hgerm := original_native_scalar_hessian_eq_of_local_values gc (φ ∘ f) F U hU hval q hq pX pY
  have hcoord := original_model_scalar_hessian_coordinates gc F pX pY q hd hy
  exact hpull.symm.trans (hgerm.trans (hcoord.trans (original_real_cover_scalar_hessian_value gc F q _ _).symm))

#print axioms original_scalar_hessian_read_in_actual_smooth_cover
run_cmd Lean.logInfo "AGY30:ACTUAL_NATIVE_SCALAR_HESSIAN_READS_SAME_FULL_AXIS_REPRESENTATIVE_NOT_PASS"
end ScalarHessianActualFullAxisRead

section SameRawActualWeightHessianRead

set_option maxHeartbeats 900000 in
/-- The same original Raw supplies the actual metric cover and exact
native Hessian values of its supplied full-axis scalar representative.
In particular this applies to the original weight, without introducing
a separate Hessian or differential coefficient as input. -/
theorem same_original_raw_scalar_hessian_full_axis_data
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    ∀ (φ : ASDGeometry.Complement S.completion → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (s : Completion.Surface disk) (F : Model 4 → ℝ),
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        F z.val = φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) →
    ∃ gc : SmoothMetric (n := 4) (Model 4),
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart) (u v : Model 4),
        S.metricData.metric.tensor (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
          (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z u)
          (ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z v) =
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)) ∧
      ∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
      ∃ e : OpenPartialHomeomorph (Model 4) (ASDGeometry.Complement S.completion),
        e z.val = ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z ∧
        ContMDiffAt (𝓡 4) (𝓡 4) ∞ e z.val ∧
        (mfderiv (𝓡 4) (𝓡 4) e z.val).IsInvertible ∧
        (∀ W : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement S.completion),
          ASDAdjoint.coverTangent ν (S.atlas.charts s).chart z
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e W z.val)) =
          W (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ∧
        (∀ X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement S.completion),
          ContMDiff (𝓡 4) (𝓡 4).tangent ∞
            (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) →
          ContMDiff (𝓡 4) (𝓡 4).tangent ∞
            (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) →
          mvfderiv (𝓡 4) (fun p => mvfderiv (𝓡 4) φ p (Y p))
              (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) (X (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))-
            mvfderiv (𝓡 4) φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
              (CovariantSobolev.leviCivitaFormula S.metricData.metric Y X (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) =
          originalRealCoverScalarHessian gc F z.val
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e X z.val))
            (NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e Y z.val))) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro φ hφ s F hF hread
  obtain ⟨gc,hgc⟩ := same_original_raw_atlas_has_smooth_cover_metric S hS s
  refine ⟨gc,hgc,?_⟩
  intro z
  obtain ⟨e,U,hU,hz,hUOff,hUe,hpoint,hf,hfi,hmetric⟩ :=
    original_complement_cover_local_metric_data S.completion (Nat.ne_of_gt hS.metric.1)
      (S.atlas.charts s).chart S.metricData.metric gc hgc z
  have hpoint' (w : Model 4) (hw : w ∈ U) :
      e w = ASDAdjoint.coverPoint ν (S.atlas.charts s).chart ⟨w,hUOff hw⟩ := hpoint ⟨w,hUOff hw⟩ hw
  refine ⟨e,hpoint z hz,hf z.val hz,hfi z.val hz,?_,?_⟩
  · intro W
    exact original_cover_tangent_on_pulled_back_field S.completion ν (S.atlas.charts s).chart
      e U hU hUOff hpoint' z hz (hf z.val hz) (hfi z.val hz) W
  · intro X Y hX hY
    have hval : EqOn (φ ∘ e) F U := by
      intro w hw
      change φ (e w) = F w
      rw [hpoint' w hw]
      exact (hread ⟨w,hUOff hw⟩).symm
    have he := original_scalar_hessian_read_in_actual_smooth_cover gc S.metricData.metric e U hU z.val hz hf hfi hmetric
      φ hφ (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart)
      (S.atlas.charts s).uniformizing_open F hF (fun w hw => (hUOff hw).1) hval X Y hX hY
    have hb := congrArg (fun p : ASDGeometry.Complement S.completion =>
      mvfderiv (𝓡 4) (fun q => mvfderiv (𝓡 4) φ q (Y q)) p (X p)-
        mvfderiv (𝓡 4) φ p (CovariantSobolev.leviCivitaFormula S.metricData.metric Y X p)) (hpoint z hz)
    exact hb.symm.trans he

#print axioms same_original_raw_scalar_hessian_full_axis_data
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_RAW_SUPPLIES_ACTUAL_WEIGHT_HESSIAN_FULL_AXIS_VALUES_NOT_PASS"
end SameRawActualWeightHessianRead

section FullAxisMetricUnitCoordinateBounds
open PhysicalTangentMetric

set_option maxHeartbeats 600000 in
/-- A vector of physical metric norm at most one has source-coordinate
norm controlled by the actual smooth orthonormal frame at that point. -/
theorem original_full_axis_metric_unit_coordinate_bound
    (g : SmoothMetric (n := 4) (Model 4)) (q u : Model 4)
    (hu : g.tensor q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u) ≤ 1) :
    ‖u‖ ≤ ∑ i : Fin 4, ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) q
      (LocalMetricFrame.frameField g (0 : Model 4) i q)‖ := by
  let V := fun i : Fin 4 => LocalMetricFrame.frameField g (0 : Model 4) i q
  let f : Fin 4 → PhysicalTangent g q := fun i => (PhysicalTangent.toNative g q).symm (V i)
  have hf : Orthonormal ℝ f := by
    apply orthonormal_iff_ite.mpr
    intro i j
    exact LocalMetricFrame.frameField_pair g (0 : Model 4) q
      (by simp [extChartAt_model_space_eq_id]) i j
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range f) :=
    (hf.linearIndependent.span_eq_top_of_card_eq_finrank' (PhysicalTensorReadout.physical_finrank g q).symm).ge
  let b : OrthonormalBasis (Fin 4) ℝ (PhysicalTangent g q) := OrthonormalBasis.mk hf hsp
  let ξ : PhysicalTangent g q := (PhysicalTangent.toNative g q).symm
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u)
  have hξ : ‖ξ‖ ≤ 1 := by
    have hs : ‖ξ‖^2 ≤ 1 := by
      rw [PhysicalTangent.norm_sq_eq_g]
      exact hu
    nlinarith [norm_nonneg ξ]
  let C : PhysicalTangent g q →L[ℝ] Model 4 := (NormedSpace.fromTangentSpace (𝕜 := ℝ) q).toContinuousLinearMap.comp
    (PhysicalTangent.toNativeCL g q).toContinuousLinearMap
  have hCb (i : Fin 4) : C (b i) = NormedSpace.fromTangentSpace (𝕜 := ℝ) q (V i) := by
    simp only [b,OrthonormalBasis.coe_mk]
    rfl
  have hCξ : C ξ = u := by
    change NormedSpace.fromTangentSpace (𝕜 := ℝ) q ((NormedSpace.fromTangentSpace (𝕜 := ℝ) q).symm u) = u
    exact ContinuousLinearEquiv.apply_symm_apply _ _
  have he : (∑ i : Fin 4, inner ℝ (b i) ξ • NormedSpace.fromTangentSpace (𝕜 := ℝ) q (V i)) = u := by
    have hh := congrArg C (b.sum_repr' ξ)
    simpa only [map_sum,map_smul,hCb,hCξ] using hh
  have hc (i : Fin 4) : ‖inner ℝ (b i) ξ‖ ≤ 1 := by
    calc
      _ ≤ ‖b i‖*‖ξ‖ := norm_inner_le_norm _ _
      _ ≤ 1 := by rw [b.norm_eq_one,one_mul]; exact hξ
  calc
    ‖u‖ = ‖∑ i : Fin 4, inner ℝ (b i) ξ • NormedSpace.fromTangentSpace (𝕜 := ℝ) q (V i)‖ := congrArg norm he.symm
    _ ≤ ∑ i : Fin 4, ‖inner ℝ (b i) ξ • NormedSpace.fromTangentSpace (𝕜 := ℝ) q (V i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 4, ‖inner ℝ (b i) ξ‖*‖NormedSpace.fromTangentSpace (𝕜 := ℝ) q (V i)‖ := by simp only [norm_smul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      exact (mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)).trans_eq (one_mul _)

set_option maxHeartbeats 300000 in
/-- The physical-unit/source-coordinate comparison is uniform on every
actual compact subset of the smooth full-axis metric source. -/
theorem original_full_axis_metric_unit_coordinates_bounded_on_compact
    (g : SmoothMetric (n := 4) (Model 4)) (K : Set (Model 4)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ u : Model 4,
      g.tensor z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u) ≤ 1 → ‖u‖ ≤ C := by
  have hc : Continuous (fun z : Model 4 => ∑ i : Fin 4,
      ‖NormedSpace.fromTangentSpace (𝕜 := ℝ) z (LocalMetricFrame.frameField g (0 : Model 4) i z)‖) :=
    continuous_finset_sum Finset.univ (fun i hi => (original_full_cover_metric_frame_smooth g i).continuous.norm)
  obtain ⟨B,hB⟩ := hK.bddAbove_image hc.continuousOn
  refine ⟨max B 0+1,by positivity,?_⟩
  intro z hz u hu
  exact (original_full_axis_metric_unit_coordinate_bound g z u hu).trans
    ((hB ⟨z,hz,rfl⟩).trans (by have := le_max_left B 0; linarith))

#print axioms original_full_axis_metric_unit_coordinates_bounded_on_compact
run_cmd Lean.logInfo "AGY30:ACTUAL_FULL_AXIS_METRIC_UNIT_VECTORS_HAVE_UNIFORM_COMPACT_SOURCE_COORDINATE_BOUND_NOT_PASS"
end FullAxisMetricUnitCoordinateBounds

section ActualCompactNativeWeightHessianBounds

set_option maxHeartbeats 300000 in
theorem original_full_axis_normalized_weight_hessian_metric_unit_bound
    (g : SmoothMetric (n := 4) (Model 4)) (U K : Set (Model 4)) (hU : IsOpen U)
    (φ : Model 4 → ℝ) (hφ : ContDiffOn ℝ ∞ φ U) (hp : ∀ z ∈ U, 0 < φ z)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ u v : Model 4,
      g.tensor z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u) ≤ 1 →
      g.tensor z ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) ≤ 1 →
      ‖(φ z)⁻¹ * originalRealCoverScalarHessian g φ z u v‖ ≤ C := by
  obtain ⟨A,hA,hH⟩ := original_full_axis_normalized_weight_hessian_compact_bound g U K hU φ hφ hp hK hKU
  obtain ⟨B,hB,hcoord⟩ := original_full_axis_metric_unit_coordinates_bounded_on_compact g K hK
  refine ⟨A*B^2,by positivity,?_⟩
  intro z hz u v hu hv
  have hub := hcoord z hz u hu
  have hvb := hcoord z hz v hv
  calc
    _ ≤ A*‖u‖*‖v‖ := hH z hz u v
    _ ≤ A*B*B := mul_le_mul (mul_le_mul_of_nonneg_left hub hA.le) hvb (norm_nonneg _) (mul_nonneg hA.le hB.le)
    _ = A*B^2 := by ring

set_option maxHeartbeats 900000 in
/-- The same original Raw, metric, weight values and positive full-axis
representative give a genuine native physical-unit Hessian bound on
every compact source chart, uniformly up to the singular axis. -/
theorem same_original_scalar_full_axis_lift_has_native_compact_hessian_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hS : S.GeometryConditions) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold;
    ∀ (φ : ASDGeometry.Complement S.completion → ℝ), ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ →
    ∀ (s : Completion.Surface disk) (F : Model 4 → ℝ),
      ContDiffOn ℝ ∞ F (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart,
        F z.val = φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) →
      (∀ z ∈ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart, 0 < F z) →
    ∀ C : Set (Model 4), IsCompact C → C ⊆ ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart →
    ∃ B : ℝ, 0 < B ∧
    ∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) ν (S.atlas.charts s).chart), z.val ∈ C →
    ∀ X Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement S.completion),
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) →
      ContMDiff (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement S.completion))) →
      S.metricData.metric.tensor (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
        (X (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) (X (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ≤ 1 →
      S.metricData.metric.tensor (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
        (Y (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) (Y (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)) ≤ 1 →
      ‖(φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))⁻¹ *
        (mvfderiv (𝓡 4) (fun p => mvfderiv (𝓡 4) φ p (Y p))
            (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z) (X (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z))-
          mvfderiv (𝓡 4) φ (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)
            (CovariantSobolev.leviCivitaFormula S.metricData.metric Y X (ASDAdjoint.coverPoint ν (S.atlas.charts s).chart z)))‖ ≤ B := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro φ hφ s F hF hread hp C hC hCU
  obtain ⟨gc,hgc,hdata⟩ := same_original_raw_scalar_hessian_full_axis_data S hS φ hφ s F hF hread
  obtain ⟨B,hB,hbound⟩ := original_full_axis_normalized_weight_hessian_metric_unit_bound gc
    (ASDGeometry.uniformizingSource S.completion ν (S.atlas.charts s).chart) C
    (S.atlas.charts s).uniformizing_open F hF hp hC hCU
  refine ⟨B,hB,?_⟩
  intro z hz X Y hX hY hXX hYY
  obtain ⟨e,he,hf,hfi,hslot,hhess⟩ := hdata z
  let u := NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e X z.val)
  let v := NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e Y z.val)
  have hu : gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u) ≤ 1 := by
    have heq := hgc z u u
    rw [hslot X] at heq
    exact heq.symm.trans_le hXX
  have hv : gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v) ≤ 1 := by
    have heq := hgc z v v
    rw [hslot Y] at heq
    exact heq.symm.trans_le hYY
  have hb := hbound z.val hz u v hu hv
  rw [hread z,← hhess X Y hX hY] at hb
  exact hb

#print axioms same_original_scalar_full_axis_lift_has_native_compact_hessian_bound
run_cmd Lean.logInfo "AGY30:SAME_ORIGINAL_WEIGHT_HAS_ACTUAL_NATIVE_PHYSICAL_UNIT_COMPACT_CHART_HESSIAN_BOUND_NOT_PASS"
end ActualCompactNativeWeightHessianBounds

end KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
