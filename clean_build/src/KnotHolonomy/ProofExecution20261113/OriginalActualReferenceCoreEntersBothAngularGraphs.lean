import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundedEndSlicesEnterTheActualTwoMinimalHessianGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarColorTimeDerivativesAreStrongInActualBoundaryL2
import KnotHolonomy.ProofExecution20261113.OriginalASDEndWeightConjugatesItsNativeScalarLaplacianExactly
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactCoreEndSlicesGiveTheActualBoundedAngularGraphs
import KnotHolonomy.ProofExecution20261113.OriginalASDCoreJetsAreBoundedOnTheSameCompactPhysicalSlab
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndCoreSuppliesActualTimeJetEnvelopes
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Family.KnotComplement
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace Matrix.Norms.Elementwise
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 560000

namespace KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs
universe u

open OriginalASDEndTimeProfileHasItsExactProductHessian
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric.PhysicalTangent
open private exponentialTimeSecondDerivative physicalMetricFrameExpansion end_vector_pair_with_time from KnotHolonomy.ProofExecution20261113.OriginalASDEndWeightConjugatesItsNativeScalarLaplacianExactly
open private actual_end_section_time_derivative timeCurveAt_center actual_end_time_field timeCurveAt endColorProjection timeCurveAt_smooth_and_derivative from KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives
open private actual_product_spatial_contraction substitute_weighted_read spatialLift_spatial_read spatialLift raisedEntries bframe spatial_trace_in_raised_coordinates from KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
open private compact_ambient_slab actualEndFrame_metric onb_of_native_frame actualEndFrame spatialVelocity four_cells_bound from KnotHolonomy.ProofExecution20261113.OriginalASDCompactCoreEndSlicesGiveTheActualBoundedAngularGraphs
open private joint_time_derivative_smooth selectedEndTime selectedEndTime_smooth actual_boundary_input_off nativeColorProjection from KnotHolonomy.ProofExecution20261113.OriginalASDCompactEndCoreSuppliesActualTimeJetEnvelopes
open private dominated_strong_lp_derivative from KnotHolonomy.ProofExecution20261113.OriginalASDScalarColorTimeDerivativesAreStrongInActualBoundaryL2


theorem bothShift :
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
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let φ := S.weight;
  let κ := fun e : Bool => -S.delta e;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  S.GeometryConditions → S.EndWeightConditions (fun _ : Bool => True) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
    ∀ (z : cyl) (hz : off e z), 1 < z.2.val →
      let q := ASDGeometry.endPoint G e z hz;
      let t := ASDGeometry.endVector G e z hz (0,1);
      let d := fun (Y : ASDAdjoint.CovariantTensor E 0) =>
        CovariantSobolev.jetAt ad g Dref.val Y 1 q ![t];
      (φ q)⁻¹ • d (fun y : P => φ y • T y) = d T + (κ e) • T q 0 ∧
      (φ q)⁻¹ • Δ (fun y : P => φ y • T y) q 0 =
        Δ T q 0 - (2 * κ e) • d T - (κ e)^2 • T q 0 := by
  intro K disk ν omega S G P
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
  intro E J g Aref Dref ad cyl off φ κ Δ hGeom hW e U hU hRegion T hT z hz ht q t d
  have hφ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ φ := hW.1.1
  have hNonzero (p : P) : φ p ≠ 0 := (hW.1.2.1 p).1.ne'
  let profile (x : ℝ) := Real.exp ((κ e) * x)
  have hProfile : ContDiff ℝ ∞ profile :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hTail (p : cyl) (hp : off e p) (htp : 1 < p.2.val) :
      φ (ASDGeometry.endPoint G e p hp) = profile p.2.val := by
    have h := hW.1.2.2.2 e p htp hp
    simpa [profile, κ] using h
  have hScalarLap := (actual_end_time_profile_has_its_native_product_hessian_and_negative_trace S
    hGeom e U hU hRegion φ hφ profile hProfile hTail z hz ht).2
  change originalRealScalarLaplacian g φ hφ q = -deriv (deriv profile) z.2.val at hScalarLap
  have hExpCalc : deriv (deriv profile) z.2.val = (κ e)^2 * profile z.2.val :=
    exponentialTimeSecondDerivative (κ e) z.2.val
  have hLap : originalRealScalarLaplacian g φ hφ q = (-(κ e)^2) * φ q := by
    rw [hScalarLap, hExpCalc, ← hTail z hz ht, neg_mul]
  have hEndDerivative (v : TangentSpace Completion.ambientEndModel z) :
      mvfderiv (𝓡 4) φ q (ASDGeometry.endVector G e z hz v) = ((κ e) * φ q) * v.2 := by
    have hp (p : cyl) (htp : 1 < p.2.val) (hp : off e p) :
        φ (ASDGeometry.endPoint G e p hp) = Real.exp (-(-(κ e)) * p.2.val) := by
      rw [neg_neg]
      exact hTail p hp htp
    have h := original_native_scalar_end_exponential_differential G φ hφ e (-(κ e)) hp z ht hz v
    simpa only [neg_neg] using h
  obtain ⟨L, hL⟩ := original_actual_endVector_is_continuous_linear_equivalence G e z hz
  have hPair (v : TangentSpace Completion.ambientEndModel z) :
      g.tensor q (ASDGeometry.endVector G e z hz v) t = v.2 :=
    end_vector_pair_with_time G S.metricData ν hGeom.metric e z ht hz v
  have hTimeUnit : g.tensor q t t = 1 := hPair (0,1)
  have hMetricDerivative (v : TangentSpace (𝓡 4) q) :
      mvfderiv (𝓡 4) φ q v = ((κ e) * φ q) * g.tensor q v t := by
    let w := L.symm v
    have hV : ASDGeometry.endVector G e z hz w = v :=
      (hL w).symm.trans (L.apply_symm_apply v)
    have hDual := hPair w
    rw [hV] at hDual
    have h := hEndDerivative w
    rw [hV, ← hDual] at h
    exact h
  have hCancel (c : ℝ) : (φ q)⁻¹ * (c * φ q) = c := by
    calc
      _ = c * ((φ q)⁻¹ * φ q) := by ring
      _ = c := by rw [inv_mul_cancel₀ (hNonzero q), mul_one]
  have hNormalized (v : TangentSpace (𝓡 4) q) :
      (φ q)⁻¹ * mvfderiv (𝓡 4) φ q v = (κ e) * g.tensor q v t := by
    rw [hMetricDerivative, ← mul_assoc, hCancel]
  have hNormalizedLaplacian :
      (φ q)⁻¹ * originalRealScalarLaplacian g φ hφ q = -(κ e)^2 := by
    rw [hLap, hCancel]
  let basis := CovariantSobolev.metricFrame g q
  let DT := Dref.val (fun p => T p 0) q
  have hJet (v : TangentSpace (𝓡 4) q) :
      CovariantSobolev.jetAt ad g Dref.val T 1 q ![v] = DT v :=
    actual_scalar_first_jet_is_native_derivative E J g Aref Dref T q ![v]
  have hCross :
      (∑ i : Fin 4, ((φ q)⁻¹ * mvfderiv (𝓡 4) φ q (basis i)) •
        CovariantSobolev.jetAt ad g Dref.val T 1 q ![basis i]) = (κ e) • d T := by
    calc
      _ = ∑ i : Fin 4, (κ e) • (g.tensor q (basis i) t • DT (basis i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hNormalized, hJet, smul_smul]
      _ = (κ e) • DT (∑ i : Fin 4, g.tensor q (basis i) t • basis i) := by
        simp only [map_sum, Finset.smul_sum, map_smul]
      _ = (κ e) • DT t := by rw [physicalMetricFrameExpansion g q t]
      _ = (κ e) • d T := congrArg (fun x : ASDAdjoint.Fiber E q => (κ e) • x) (hJet t).symm
  refine ⟨?_, ?_⟩
  · have hFirst := actual_scalar_first_jet_weight_leibniz E J g Aref Dref φ hφ T hT q ![t]
    change d (fun p : P => φ p • T p) = φ q • d T + mvfderiv (𝓡 4) φ q t • T q 0 at hFirst
    have hTimeDerivative : mvfderiv (𝓡 4) φ q t = (κ e) * φ q := by
      rw [hMetricDerivative, hTimeUnit, mul_one]
    rw [hFirst, hTimeDerivative]
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (hNonzero q), one_smul, hCancel]
  · have hDelta := original_scalar_weight_conjugated_native_delta_product E J g Aref Dref
      φ hφ hNonzero T hT q
    change (φ q)⁻¹ • Δ (fun p : P => φ p • T p) q 0 =
      Δ T q 0 + (-2 : ℝ) • (∑ i : Fin 4, ((φ q)⁻¹ * mvfderiv (𝓡 4) φ q (basis i)) •
        CovariantSobolev.jetAt ad g Dref.val T 1 q ![basis i]) +
      ((φ q)⁻¹ * originalRealScalarLaplacian g φ hφ q) • T q 0 at hDelta
    rw [hCross, hNormalizedLaplacian] at hDelta
    simpa only [smul_smul, neg_mul, neg_smul, sub_eq_add_neg] using hDelta

theorem bothTime :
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
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let φ := S.weight;
  let κ := fun e : Bool => -S.delta e;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  S.GeometryConditions → S.EndWeightConditions (fun _ : Bool => True) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  let C := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let read := fun (q : P) (a : ASDAdjoint.Fiber E q) => (idColor
    (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient E e q a) : C);
  ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
    ∀ (z : cyl) (hz : off e z), 1 < z.2.val →
      let q := ASDGeometry.endPoint G e z hz;
      let v := ASDGeometry.endVector G e z hz (0,1);
      let timeCurve := fun (s : ℝ) =>
        (z.1, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else z.2);
      let coeff := fun (s : ℝ) => (idColor
        (OriginalASDDataToCoulombQuotient.originalModelAdjointCoefficientRetraction
          ((OriginalASDDataToCoulombQuotient.originalActualAdjointEndSection E e
            (fun y => T y 0) (timeCurve s)).restrictScalars ℝ)) : C);
      ContDiffAt ℝ ∞ coeff z.2.val ∧
      coeff z.2.val = read q (T q 0) ∧
      deriv coeff z.2.val = read q (CovariantSobolev.jetAt ad g Dref.val T 1 q ![v]) ∧
      deriv (deriv coeff) z.2.val = read q (CovariantSobolev.jetAt ad g Dref.val T 2 q ![v,v]) ∧
      read q ((φ q)⁻¹ • Δ (fun y : P => φ y • T y) q 0) =
        read q (Δ T q 0) - (2 * κ e) • deriv coeff z.2.val - (κ e)^2 • coeff z.2.val
:= by
  intro K disk ν omega S G P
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
  intro E J g Aref Dref ad cyl off φ κ Δ hGeom hWeight e U hU hRegion C idColor read T hT z hz ht
    q v timeCurve coeff
  let σ : ASDAdjoint.Section E := fun p => T p 0
  have hσ : ASDAdjoint.SmoothSection E J σ := original_smooth_scalar_tensor_section E J T hT
  obtain ⟨hSmooth,hVal,hFirst⟩ :=
    actual_end_section_time_derivative S hGeom e σ hσ z z.2.val ht z (timeCurveAt_center z) hz
  change ContDiffAt ℝ ∞ coeff z.2.val at hSmooth
  change coeff z.2.val = read q (T q 0) at hVal
  change HasDerivAt coeff (read q (Dref.val σ q v)) z.2.val at hFirst
  have hJet : CovariantSobolev.jetAt ad g Dref.val T 1 q ![v] = Dref.val σ q v :=
    actual_scalar_first_jet_is_native_derivative E J g Aref Dref T q ![v]
  have hd₁ : deriv coeff z.2.val = read q (CovariantSobolev.jetAt ad g Dref.val T 1 q ![v]) := by
    rw [hJet]
    exact hFirst.deriv
  obtain ⟨X,hX,hXNear,hParallel⟩ := actual_end_time_field S hGeom e U hU hRegion z hz ht
  have hXq : X q = v := by
    obtain ⟨_,h⟩ := hXNear.self_of_nhds
    exact h
  let R : ASDAdjoint.Section E := fun p => Dref.val σ p (X p)
  have hR : ASDAdjoint.SmoothSection E J R :=
    original_native_directional_adjoint_derivative_of_smooth_section_is_smooth
      E J Aref Dref σ hσ X hX
  let cR : ℝ → C := fun s =>
    endColorProjection (originalActualAdjointEndSection E e R (timeCurveAt z s))
  have hCurve := (timeCurveAt_smooth_and_derivative z z.2.val (lt_trans zero_lt_one ht)).1
  have hNear : ∀ᶠ s in 𝓝 z.2.val, ∃ hs : off e (timeCurveAt z s),
      X (ASDGeometry.endPoint G e (timeCurveAt z s) hs) =
        ASDGeometry.endVector G e (timeCurveAt z s) hs (0,1) := by
    have hCenter : Tendsto (timeCurveAt z) (𝓝 z.2.val) (𝓝 z) := by
      simpa only [timeCurveAt_center] using hCurve.continuousAt.tendsto
    exact hCenter.eventually hXNear
  have hDerivativeGerm : deriv coeff =ᶠ[𝓝 z.2.val] cR := by
    filter_upwards [Ioi_mem_nhds ht,hNear] with s hs hXs
    obtain ⟨hoff,hXs⟩ := hXs
    let p := timeCurveAt z s
    let q' := ASDGeometry.endPoint G e p hoff
    let v' := ASDGeometry.endVector G e p hoff (0,1)
    obtain ⟨_,_,hσs⟩ :=
      actual_end_section_time_derivative S hGeom e σ hσ z s hs p rfl hoff
    obtain ⟨_,hRs,_⟩ :=
      actual_end_section_time_derivative S hGeom e R hR z s hs p rfl hoff
    have hValue : cR s = read q' (R q') := hRs
    have hTime : deriv coeff s = read q' (Dref.val σ q' v') := hσs.deriv
    change X q' = v' at hXs
    rw [hTime,hValue,← hXs]
  obtain ⟨_,_,hRFirst⟩ :=
    actual_end_section_time_derivative S hGeom e R hR z z.2.val ht z (timeCurveAt_center z) hz
  have hJ₂ : CovariantSobolev.jetAt ad g Dref.val T 2 q ![v,v] = Dref.val R q v := by
    have h := original_adjoint_scalar_second_jet_native_value E J g Aref Dref T hT X X hX hX q
    rw [hParallel, map_zero, sub_zero, hXq] at h
    exact h
  have hd₂ : deriv (deriv coeff) z.2.val =
      read q (CovariantSobolev.jetAt ad g Dref.val T 2 q ![v,v]) := by
    rw [hDerivativeGerm.deriv_eq, hJ₂]
    exact hRFirst.deriv
  refine ⟨hSmooth,hVal,hd₁,hd₂,?_⟩
  have hW := (bothShift
      S hGeom hWeight e U hU hRegion T hT z hz ht).2
  let L : ASDAdjoint.Fiber E q →L[ℝ] C :=
    idColor.toLinearIsometry.toContinuousLinearMap.comp
      (originalActualAdjointEndCoefficientLinear E e q)
  have hL (a : ASDAdjoint.Fiber E q) : L a = read q a :=
    congrArg idColor (original_actual_adjoint_end_coefficient_linear_full_value E e q a)
  rw [← hL, hW]
  simp only [map_sub, map_smul]
  simp only [hL]
  rw [hd₁,hVal]

theorem bothPointwise :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => -S.delta e;
  S.GeometryConditions → S.EndWeightConditions (fun _ : Bool => True) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle) (tm : Completion.PositiveTime), 1 < tm.val →
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    let d := nativeSmoothD0 cov hcov;
    let div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov;
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
      ∀ (hp : ∀ y : B, off e (y.val,tm)) (sl : ConeSmoothSection Kb C),
        let read := fun (p : P) (x : ASDAdjoint.Fiber E p) =>
          (idColor (originalActualAdjointEndCoefficient E e p x) : C);
        let q := fun y : B => ASDGeometry.endPoint G e (y.val,tm) (hp y);
        (∀ y : B, sl y = read (q y) (T (q y) 0)) →
        (∀ (y : B) (w : TangentSpace Completion.ambientEndModel (y.val,tm)), w.2 = 0 →
          let v := ASDGeometry.endVector G e (y.val,tm) (hp y) w;
          let Z := ASDGeometry.endSpatialVector G e (y.val,tm) (hp y) w;
          read (q y) (CovariantSobolev.jetAt ad g Dref.val T 1 (q y) ![v]) =
            cov (fun b : B => sl b) y Z) →
        ∀ y : B,
          let timeCurve := fun (s : ℝ) =>
            (y.val, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else tm);
          let coeff := fun (s : ℝ) => (idColor
            (originalModelAdjointCoefficientRetraction
              ((originalActualAdjointEndSection E e
                (fun p => T p 0) (timeCurve s)).restrictScalars ℝ)) : C);
          let spatial := -(div (d sl) y);
          let temporal := deriv (deriv coeff) tm.val;
          ContDiffAt ℝ ∞ coeff tm.val ∧ coeff tm.val = sl y ∧
          read (q y) (Δ T (q y) 0) = spatial - temporal ∧
          read (q y) ((φ (q y))⁻¹ • Δ (fun p : P => φ p • T p) (q y) 0) =
            spatial - temporal - (2 * κ e) • deriv coeff tm.val - (κ e)^2 • sl y
:= by
  intro K disk ν omega S G P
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
  intro E J g Aref Dref ad cyl off C idColor Δ φ κ hGeom hWeight e U hU hRegion hν z₀ tm ht
    Kb B A hA hreg cov hcov d div T hT
  intro hp sl read q hValue hSpatial
  intro y timeCurve coeff spatial temporal
  let p := (y.val,tm)
  let Q := q y
  let τ := ASDGeometry.endVector G e p (hp y) (0,1)
  let H : (TangentSpace (𝓡 4) Q) [×2]→L[ℝ] ASDAdjoint.Fiber E Q :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 2 Q
  have hh (v : Fin 2 → TangentSpace (𝓡 4) Q) :
      H v = CovariantSobolev.jetAt ad g Dref.val T 2 Q v :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT 2 Q) v
  obtain ⟨hsmooth,hvalue,_,htime,hweighted⟩ :=
    bothTime
      S hGeom hWeight e U hU hRegion T hT p (hp y) ht
  have hCoeff : coeff tm.val = sl y := hvalue.trans (hValue y).symm
  have hTime : temporal = read Q (H ![τ,τ]) := by
    rw [hh]
    exact htime
  let inc : B → UnitS3 := Subtype.val
  let velocity (b : B) (u : TangentSpace (𝓡 3) b) : TangentSpace Completion.ambientEndModel (b.val,tm) :=
    (mfderiv (𝓡 3) (𝓡 3) inc b u,0)
  let lift (b : B) : TangentSpace (𝓡 3) b →L[ℝ] TangentSpace (𝓡 4) (q b) :=
    spatialLift G e tm b (hp b)
  let α := d sl
  let readL : ASDAdjoint.Fiber E Q →L[ℝ] C := idColor.toLinearIsometry.toContinuousLinearMap.comp
    (originalActualAdjointEndCoefficientLinear E e Q)
  have hL (x : ASDAdjoint.Fiber E Q) : readL x = read Q x :=
    congrArg idColor (original_actual_adjoint_end_coefficient_linear_full_value E e Q x)
  have hDiv : readL (∑ i : Fin 3, ∑ j : Fin 3, raisedEntries Kb (ν : ℝ) z₀ y i j •
      H ![lift y (bframe Kb z₀ y i),lift y (bframe Kb z₀ y j)]) = div α y :=
    @actual_product_spatial_contraction K disk ν omega S hGeom e U hU hRegion
      hν z₀ tm ht T hT hp sl hSpatial y H readL hh hL
  have hTimeSpatialZero : ASDGeometry.endSpatialVector G e p (hp y) (0,1) = 0 := by
    unfold ASDGeometry.endSpatialVector
    exact map_zero _
  have hBoundary : ASDGeometry.endBoundaryPoint G e p (hp y) = y := Subtype.ext rfl
  have hZero (u : TangentSpace (𝓡 3) y) : patchedConeInner Kb (ν : ℝ) y u 0 = 0 := by
    have h := patchedConeInner_smul_right Kb (ν : ℝ) (0 : ℝ) y u (0 : TangentSpace (𝓡 3) y)
    simpa only [zero_smul,zero_mul] using h
  have hgTime : g.tensor Q τ τ = 1 := by
    have h := hGeom.metric.2.2 e p ht (hp y) (0,1) (0,1)
    rw [hTimeSpatialZero,hBoundary] at h
    change g.tensor Q τ τ = 1*1 + patchedConeInner Kb (ν : ℝ) y 0 0 at h
    simpa only [mul_one,hZero,add_zero] using h
  have hgMixed (u : TangentSpace (𝓡 3) y) : g.tensor Q (lift y u) τ = 0 := by
    have h := hGeom.metric.2.2 e p ht (hp y) (velocity y u) (0,1)
    rw [hTimeSpatialZero, spatialLift_spatial_read G e tm y (hp y) u,hBoundary] at h
    change g.tensor Q (lift y u) τ = 0*1 + patchedConeInner Kb (ν : ℝ) y u 0 at h
    simpa only [zero_mul,hZero,zero_add] using h
  have hgSpace (u w : TangentSpace (𝓡 3) y) :
      g.tensor Q (lift y u) (lift y w) = patchedConeInner Kb (ν : ℝ) y u w := by
    have h := hGeom.metric.2.2 e p ht (hp y) (velocity y u) (velocity y w)
    rw [spatialLift_spatial_read G e tm y (hp y) u,
      spatialLift_spatial_read G e tm y (hp y) w, hBoundary] at h
    change g.tensor Q (lift y u) (lift y w) = 0*0 + patchedConeInner Kb (ν : ℝ) y u w at h
    simpa only [zero_mul,zero_add] using h
  let V : Fin 4 → TangentSpace (𝓡 4) Q := Fin.cons τ
    (fun j => lift y (patchedConeFrame Kb (ν : ℝ) z₀ y j))
  have hV : ∀ i j : Fin 4, g.tensor Q (V i) (V j) = if i = j then 1 else 0 := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simpa [V] using hgTime
      · change g.tensor Q τ (lift y (patchedConeFrame Kb (ν : ℝ) z₀ y j')) = _
        rw [g.symmetric,hgMixed,ite_eq_right (Ne.symm (Fin.succ_ne_zero j'))]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · change g.tensor Q (lift y (patchedConeFrame Kb (ν : ℝ) z₀ y i')) τ = _
        rw [hgMixed]
        simp
      · change g.tensor Q (lift y (patchedConeFrame Kb (ν : ℝ) z₀ y i'))
          (lift y (patchedConeFrame Kb (ν : ℝ) z₀ y j')) = _
        rw [hgSpace,patchedConeFrame_inner Kb hν.ne']
        simp only [Fin.succ_inj]
  have hCore : Δ T Q 0 = -(∑ i : Fin 4, H ![V i,V i]) := by
    have h := original_scalar_second_jet_trace E J g Aref Dref T hT Q
    have hDelta : Δ T Q 0 = -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g Q)⁻¹ i j •
      CovariantSobolev.jetAt ad g Dref.val T 2 Q ![CovariantSobolev.tangentFrame Q i,CovariantSobolev.tangentFrame Q j]) :=
      rfl
    calc
      _ = _ := hDelta
      _ = -(∑ i : Fin 4, CovariantSobolev.jetAt ad g Dref.val T 2 Q
          ![CovariantSobolev.metricFrame g Q i,CovariantSobolev.metricFrame g Q i]) :=
        congrArg Neg.neg h.symm
      _ = -(∑ i : Fin 4, H ![CovariantSobolev.metricFrame g Q i,CovariantSobolev.metricFrame g Q i]) :=
        congrArg Neg.neg (Finset.sum_congr rfl (fun i _ => (hh _).symm))
      _ = _ := congrArg Neg.neg (original_metric_trace_equals_actual_orthonormal_frame g Q H V hV)
  have hRaised := spatial_trace_in_raised_coordinates
    (E := TangentSpace (𝓡 4) Q) (F := ASDAdjoint.Fiber E Q) Kb hν.ne' z₀ y (lift y) H
  have hUnweighted : read Q (Δ T Q 0) = spatial - temporal := by
    rw [← hL,hCore,Fin.sum_univ_succ]
    change readL (-(H ![τ,τ] +
      ∑ j : Fin 3, H ![lift y (patchedConeFrame Kb (ν : ℝ) z₀ y j),lift y (patchedConeFrame Kb (ν : ℝ) z₀ y j)])) = _
    rw [hRaised,
      map_neg, map_add, hDiv, hL, ← hTime]
    change -(temporal + div α y) = -(div α y) - temporal
    abel
  refine ⟨hsmooth,hCoeff,hUnweighted,?_⟩
  change read Q ((φ Q)⁻¹ • Δ (fun b : P => φ b • T b) Q 0) = _
  change read Q ((φ Q)⁻¹ • Δ (fun b : P => φ b • T b) Q 0) =
    read Q (Δ T Q 0) - (2 * κ e) • deriv coeff tm.val - κ e ^ 2 • coeff tm.val at hweighted
  have hFinal := substitute_weighted_read (read Q ((φ Q)⁻¹ • Δ (fun b : P => φ b • T b) Q 0))
    (read Q (Δ T Q 0)) spatial temporal (deriv coeff tm.val) (coeff tm.val) (sl y) (κ e)
    hweighted hUnweighted hCoeff
  exact hFinal

theorem bothSplit :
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
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => -S.delta e;
  S.GeometryConditions → S.EndWeightConditions (fun _ : Bool => True) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle) (tm : Completion.PositiveTime), 1 < tm.val →
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    let d := nativeSmoothD0 cov hcov;
    let div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov;
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
      ∃ (hp : ∀ y : B, off e (y.val,tm)) (sl : ConeSmoothSection Kb C),
        let read := fun (p : P) (x : ASDAdjoint.Fiber E p) =>
          (idColor (originalActualAdjointEndCoefficient E e p x) : C);
        let q := fun y : B => ASDGeometry.endPoint G e (y.val,tm) (hp y);
        (∀ y : B, sl y = read (q y) (T (q y) 0)) ∧
        ∀ y : B,
          let timeCurve := fun (s : ℝ) =>
            (y.val, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else tm);
          let coeff := fun (s : ℝ) => (idColor
            (originalModelAdjointCoefficientRetraction
              ((originalActualAdjointEndSection E e
                (fun p => T p 0) (timeCurve s)).restrictScalars ℝ)) : C);
          let spatial := -(div (d sl) y);
          let temporal := deriv (deriv coeff) tm.val;
          ContDiffAt ℝ ∞ coeff tm.val ∧ coeff tm.val = sl y ∧
          read (q y) (Δ T (q y) 0) = spatial - temporal ∧
          read (q y) ((φ (q y))⁻¹ • Δ (fun p : P => φ p • T p) (q y) 0) =
            spatial - temporal - (2 * κ e) • deriv coeff tm.val - (κ e)^2 • sl y
:= by
  intro K disk ν omega S G P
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
  intro E J g Aref Dref ad cyl off C idColor Δ φ κ hGeom hWeight e U hU hRegion hν z₀ tm ht
    Kb B A hA hreg cov hcov d div T hT
  obtain ⟨hp,sl,hValue,hSpatial⟩ :=
    OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection.same_original_native_reference_spatial_scalar_jet_is_the_boundary_covariant_derivative
      S hGeom e tm ht T hT
  refine ⟨hp,sl,?_⟩
  intro read q
  refine ⟨hValue,?_⟩
  intro y
  exact @bothPointwise K disk ν omega S hGeom hWeight e U hU hRegion
    hν z₀ tm ht T hT hp sl hValue hSpatial y

theorem actualSlab :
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
  letI := G.ambientT2;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => -S.delta e;
  let μ := S.measure;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  S.GeometryConditions → S.EndWeightConditions (fun _ : Bool => True) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle),
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let μb := patchedConeMeasure Kb (ν : ℝ);
    let EndR := Lp C 2 μb;
    let EndH := FixedCone.H Kb (ν : ℝ);
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    let d := nativeSmoothD0 cov hcov;
    let div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov;
    let H := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
    ∀ (ι : EndR →ₗᵢ[ℝ] EndH),
      (∀ f : EndR, (fun y : B => ι f y) =ᵐ[μb] fun y => FixedCone.zeroFormInclusion (f y)) →
    S.BoundaryIsFlat →
    ∀ (core : Core) (a b : ℝ), 1 < a → a ≤ b →
      let T := core.val.val;
      ∃ M > (0 : ℝ), ∀ tm : Completion.PositiveTime, tm.val ∈ Set.Icc a b →
        ∃ (hp : ∀ y : B, off e (y.val,tm)) (sl : ConeSmoothSection Kb C),
          let read := fun (p : P) (x : ASDAdjoint.Fiber E p) =>
            (idColor (originalActualAdjointEndCoefficient E e p x) : C);
          let q := fun y : B => ASDGeometry.endPoint G e (y.val,tm) (hp y);
          let temporalCoeff := fun (y : B) (s : ℝ) =>
            (idColor (originalModelAdjointCoefficientRetraction
              ((originalActualAdjointEndSection E e (fun p => T p 0)
                (y.val, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else tm)).restrictScalars ℝ)) : C);
          let Δb := -(div (d sl));
          let q0 : FixedCone.SmoothExtended Kb := (sl,0);
          let q1 : FixedCone.SmoothExtended Kb := (0,-d sl);
          let q2 : FixedCone.SmoothExtended Kb := (Δb,0);
          let field := FixedCone.smoothNativeField Kb;
          let coord := FixedCone.fieldCoordinates Kb (ν : ℝ) z₀;
          (∀ y : B, sl y = read (q y) (T (q y) 0) ∧
            ContDiffAt ℝ ∞ (temporalCoeff y) tm.val ∧ temporalCoeff y tm.val = sl y ∧
            read (q y) (Δ T (q y) 0) = Δb y - deriv (deriv (temporalCoeff y)) tm.val ∧
            read (q y) ((φ (q y))⁻¹ • Δ (fun p : P => φ p • T p) (q y) 0) =
              Δb y - deriv (deriv (temporalCoeff y)) tm.val -
                (2 * κ e) • deriv (temporalCoeff y) tm.val - (κ e)^2 • sl y) ∧
          (∀ y : B, ‖coord (field q0) y‖ ≤ M ∧ ‖coord (field q1) y‖ ≤ M ∧
            ‖coord (field q2) y‖ ≤ M ∧ ‖deriv (temporalCoeff y) tm.val‖ ≤ M ∧
            ‖deriv (deriv (temporalCoeff y)) tm.val‖ ≤ M) ∧
          ∃ (hf : MemLp (fun y : B => sl y) 2 μb)
            (hΔ : MemLp (fun y : B => Δb y) 2 μb)
            (h1 : FixedCone.NativeMemL2 Kb (ν : ℝ) z₀ (field q1)),
            let v := FixedCone.toH Kb (ν : ℝ) z₀ (field q1) h1;
            (ι (hf.toLp (fun y : B => sl y)),v) ∈ H.graph ∧
            (v,ι (hΔ.toLp (fun y : B => Δb y))) ∈ H.graph ∧
            inner ℝ (ι (hf.toLp (fun y : B => sl y))) (ι (hΔ.toLp (fun y : B => Δb y))) = ‖v‖^2 := by
  classical
  intro K disk ν omega S G P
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
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref cyl off C idColor Δ φ κ μ Core hGeom hWeight e U hU hRegion hν z₀
    Kb B μb EndR EndH A hA hreg cov hcov d div H ι hι hFlat core a b ha _hab T
  let ad := ASDAdjoint.AdjointModel
  have hT : CovariantSobolev.SmoothTensor ad T := core.val.property.1
  have hνNat : 0 < ν := by exact_mod_cast hν
  obtain ⟨Q,hQ,hQRead⟩ := compact_ambient_slab G e a b (zero_lt_one.trans ha)
  obtain ⟨N,hN,hJets⟩ :=
    OriginalASDCoreJetsAreBoundedOnTheSameCompactPhysicalSlab.the_same_original_core_jets_are_uniformly_bounded_on_actual_compact_subsets
      S hGeom hνNat Q hQ core
  refine ⟨5*N,by positivity,?_⟩
  intro tm htm
  have ht : 1 < tm.val := ha.trans_le htm.1
  obtain ⟨hp,sl,hSl,hReadback⟩ :=
    bothSplit
      S hGeom hWeight e U hU hRegion hν z₀ tm ht T hT
  obtain ⟨hp',sl',hSl',hSpatial⟩ :=
    OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection.same_original_native_reference_spatial_scalar_jet_is_the_boundary_covariant_derivative
      S hGeom e tm ht T hT
  have hSame : sl' = sl := by
    apply ContMDiffSection.ext
    intro y
    exact (hSl' y).trans (hSl y).symm
  refine ⟨hp,sl,?_⟩
  intro read q temporalCoeff Δb q0 q1 q2 field coord
  refine ⟨fun y => ⟨hSl y,hReadback y⟩,?_⟩
  have hBounds (y : B) :
      ‖coord (field q0) y‖ ≤ 5*N ∧ ‖coord (field q1) y‖ ≤ 5*N ∧
      ‖coord (field q2) y‖ ≤ 5*N ∧ ‖deriv (temporalCoeff y) tm.val‖ ≤ 5*N ∧
      ‖deriv (deriv (temporalCoeff y)) tm.val‖ ≤ 5*N := by
    let p := q y
    have hpQ : p.val ∈ Q := hQRead (y.val,tm) htm
    let W := actualEndFrame G e tm y (hp y) (ν : ℝ) z₀
    have hW : ∀ i j, g.tensor p (W i) (W j) = if i = j then 1 else 0 :=
      actualEndFrame_metric G S.metricData ν hν.ne' hGeom.metric e tm ht y (hp y) z₀
    obtain ⟨bE,hBasis⟩ := onb_of_native_frame g p W hW
    let jet (k : ℕ) := CovariantSobolev.jetAt ad g Dref.val T k p
    have hCell (j : Fin 3) (a : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4) :
        ‖jet j.val (fun i => W (a i))‖ ≤ N := by
      let Jm := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT j.val p
      have hVal : ⇑Jm = fun v => jet j.val v :=
        AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT j.val p
      have hSq := LiteralJetReadout.weightedJet_norm_sq_of_jetAt ad g Dref.val
        ASDDomains.coefficientBasis (fun _ => 1) T j.val p Jm hVal.symm bE
      have hTerms (k : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4) :
          physicalTensor g p Jm (fun i => bE (k i)) =
            jet j.val (fun i => W (k i)) := by
        change Jm (fun i => toNative g p (bE (k i))) = _
        rw [hVal]
        simp only [hBasis]
      simp only [one_pow,one_mul] at hSq
      have hSums :
          (∑ k : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4,
            ‖physicalTensor g p Jm (fun i => bE (k i))‖^2) =
          ∑ k : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4, ‖jet j.val (fun i => W (k i))‖^2 :=
        Finset.sum_congr rfl fun k _ =>
          congrArg (fun x : ASDAdjoint.Fiber E p => ‖x‖^2) (hTerms k)
      apply (sq_le_sq₀ (norm_nonneg _) hN.le).mp
      have hOne : ‖jet j.val (fun i => W (a i))‖^2 ≤
          ∑ k : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4, ‖jet j.val (fun i => W (k i))‖^2 :=
        Finset.single_le_sum (f := fun k : Fin (CovariantSobolev.tensorRank 0 j.val) → Fin 4 =>
          ‖jet j.val (fun i => W (k i))‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      rw [← hSums, ← hSq] at hOne
      exact hOne.trans ((sq_le_sq₀ (norm_nonneg _) hN.le).mpr (hJets p hpQ j))
    have hFirst (i : Fin 4) : ‖jet 1 ![W i]‖ ≤ N := by
      have hFn : (fun _ : Fin 1 => W i) = ![W i] := by
        funext k
        fin_cases k
        rfl
      calc
        ‖jet 1 ![W i]‖ = ‖jet 1 (fun _ : Fin 1 => W i)‖ :=
          congrArg (fun w : Fin 1 → TangentSpace (𝓡 4) p => ‖jet 1 w‖) hFn.symm
        _ ≤ N := hCell 1 (fun _ => i)
    have hSecond (i : Fin 4) : ‖jet 2 ![W i,W i]‖ ≤ N := by
      have hFn : (fun _ : Fin 2 => W i) = ![W i,W i] := by
        funext k
        fin_cases k <;> rfl
      calc
        ‖jet 2 ![W i,W i]‖ = ‖jet 2 (fun _ : Fin 2 => W i)‖ :=
          congrArg (fun w : Fin 2 → TangentSpace (𝓡 4) p => ‖jet 2 w‖) hFn.symm
        _ ≤ N := hCell 2 (fun _ => i)
    have hZero : ‖T p 0‖ ≤ N := by
      have hVal : jet 0 (fun _ : Fin 0 => W 0) = T p 0 := by
        change T p (fun x => FiberBundle.extend (Model 4) (W 0) p) = T p 0
        exact congrArg (T p) (Subsingleton.elim _ _)
      have hb := hCell 0 (fun _ => 0)
      change ‖jet 0 (fun _ : Fin 0 => W 0)‖ ≤ N at hb
      rwa [hVal] at hb
    have hReadNorm (x : ASDAdjoint.Fiber E p) : ‖read p x‖ = ‖x‖ := by
      obtain ⟨F,hF⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E e (y.val,tm) (hp y)
      exact (idColor.norm_map _).trans ((congrArg norm (hF x)).trans (F.norm_map _))
    have hSlNorm : ‖sl y‖ ≤ N := by
      rw [hSl y]
      change ‖read p (T p 0)‖ ≤ N
      exact (hReadNorm _).trans_le hZero
    obtain ⟨_,_,hD1,hD2,_⟩ :=
      bothTime
        S hGeom hWeight e U hU hRegion T hT (y.val,tm) (hp y) ht
    have hT1 : deriv (temporalCoeff y) tm.val = read p (jet 1 ![W 0]) := hD1
    have hT2 : deriv (deriv (temporalCoeff y)) tm.val = read p (jet 2 ![W 0,W 0]) := hD2
    have hTime1 : ‖deriv (temporalCoeff y) tm.val‖ ≤ N := by
      rw [hT1,hReadNorm]
      exact hFirst 0
    have hTime2 : ‖deriv (deriv (temporalCoeff y)) tm.val‖ ≤ N := by
      rw [hT2,hReadNorm]
      exact hSecond 0
    let F := patchedConeFrame Kb (ν : ℝ) z₀ y
    have hSpatialNorm (i : Fin 3) : ‖d sl y (F i)‖ ≤ N := by
      have hs := hSpatial y (spatialVelocity e tm y (F i)) rfl
      have hs' : read p (jet 1 ![W i.succ]) =
          cov (fun y' : B => sl' y') y
            (ASDGeometry.endSpatialVector G e (y.val,tm) (hp y) (spatialVelocity e tm y (F i))) := hs
      have hz : ASDGeometry.endSpatialVector G e (y.val,tm) (hp y) (spatialVelocity e tm y (F i)) =
          F i := spatialLift_spatial_read G e tm y (hp y) (F i)
      rw [hz,hSame] at hs'
      change read p (jet 1 ![W i.succ]) = d sl y (F i) at hs'
      rw [← hs',hReadNorm]
      exact hFirst i.succ
    let H2 := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 2 p
    have hh : ⇑H2 = fun v => jet 2 v :=
      AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT 2 p
    have hTrace : Δ T p 0 = -(∑ i : Fin 4, jet 2 ![W i,W i]) := by
      have h := original_scalar_second_jet_trace E J g Aref Dref T hT p
      calc
        Δ T p 0 = -(∑ i : Fin 4, jet 2
          ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i]) :=
          congrArg Neg.neg h.symm
        _ = -(∑ i : Fin 4, H2
          ![CovariantSobolev.metricFrame g p i,CovariantSobolev.metricFrame g p i]) :=
          congrArg Neg.neg (Finset.sum_congr rfl (fun i _ => (congrFun hh _).symm))
        _ = -(∑ i : Fin 4, H2 ![W i,W i]) :=
          congrArg Neg.neg (original_metric_trace_equals_actual_orthonormal_frame g p H2 W hW)
        _ = _ := congrArg Neg.neg (Finset.sum_congr rfl (fun i _ => congrFun hh _))
    have hDelta : ‖read p (Δ T p 0)‖ ≤ 4*N := by
      rw [hReadNorm,hTrace,norm_neg]
      calc
        _ ≤ ∑ i : Fin 4, ‖jet 2 ![W i,W i]‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin 4, N := Finset.sum_le_sum fun i _ => hSecond i
        _ = _ := by simp [nsmul_eq_mul]
    have hSplit : read p (Δ T p 0) = Δb y - deriv (deriv (temporalCoeff y)) tm.val :=
      (hReadback y).2.2.1
    have hDeltaB : ‖Δb y‖ ≤ 5*N := by
      rw [← (eq_sub_iff_add_eq.mp hSplit)]
      exact (norm_add_le _ _).trans (by linarith [hDelta,hTime2])
    have hQ0 : ‖coord (field q0) y‖ ≤ N := by
      change ‖FixedCone.fieldCoordinates Kb (ν : ℝ) z₀ (FixedCone.nativeZeroForm Kb fun x => sl x) y‖ ≤ N
      rw [FixedCone.nativeZeroForm_coordinates,FixedCone.zeroFormInclusion_norm]
      exact hSlNorm
    have hQ2 : ‖coord (field q2) y‖ ≤ 5*N := by
      change ‖FixedCone.fieldCoordinates Kb (ν : ℝ) z₀ (FixedCone.nativeZeroForm Kb fun x => Δb x) y‖ ≤ 5*N
      rw [FixedCone.nativeZeroForm_coordinates,FixedCone.zeroFormInclusion_norm]
      exact hDeltaB
    have hQ1 : ‖coord (field q1) y‖ ≤ 2*N := by
      change ‖WithLp.toLp 2 ![(0 : C),-d sl y (F 0),-d sl y (F 1),-d sl y (F 2)]‖ ≤ 2*N
      apply four_cells_bound _ N hN.le
      intro j
      fin_cases j
      · change ‖(0 : C)‖ ≤ N
        simpa only [norm_zero] using hN.le
      · exact (norm_neg _).trans_le (hSpatialNorm 0)
      · exact (norm_neg _).trans_le (hSpatialNorm 1)
      · exact (norm_neg _).trans_le (hSpatialNorm 2)
    exact ⟨hQ0.trans (by linarith),hQ1.trans (by linarith),hQ2,
      hTime1.trans (by linarith),hTime2.trans (by linarith)⟩
  refine ⟨hBounds,?_⟩
  exact
    OriginalASDBoundedEndSlicesEnterTheActualTwoMinimalHessianGraphs.the_same_bounded_end_slices_have_their_actual_two_angular_graphs
      S hFlat e hν z₀ ι hι sl (5*N) (by positivity) (fun p =>
        ⟨(hBounds p).1,(hBounds p).2.1,(hBounds p).2.2.1⟩)

theorem dominatedLPContinuous
    {α C : Type*} [MeasurableSpace α] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {μ : Measure α} {I : Set ℝ} (hOpen : IsOpen I)
    {m : α → ℝ} (hm : MemLp m 2 μ)
    (f : ℝ → α → C) (X : ℝ → Lp C 2 μ)
    (hX : ∀ t ∈ I, (fun y => X t y) =ᵐ[μ] f t)
    (hCont : ∀ t ∈ I, ∀ y, ContinuousAt (fun s => f s y) t)
    (hBound : ∀ᵐ y ∂μ, ∀ t ∈ I, ‖f t y‖ ≤ m y)
    (t : ℝ) (ht : t ∈ I) : ContinuousAt X t := by
  let l := 𝓝 t
  let err := fun (s : ℝ) (y : α) => f s y - f t y
  let bound := fun y : α => ‖((2 : ℝ) • m) y‖ₑ ^ (2 : ℝ)
  have hNear : ∀ᶠ s in l, s ∈ I := hOpen.mem_nhds ht
  have hErr (s : ℝ) (hs : s ∈ I) : (fun y => (X s - X t) y) =ᵐ[μ] err s := by
    filter_upwards [Lp.coeFn_sub (X s) (X t), hX s hs, hX t ht] with y hsub hs' ht'
    change (X s - X t) y = f s y - f t y
    rw [hsub,Pi.sub_apply,hs',ht']
  have hMeas (s : ℝ) (hs : s ∈ I) : AEStronglyMeasurable (err s) μ :=
    (Lp.aestronglyMeasurable (X s - X t)).congr (hErr s hs)
  have hDom : ∀ᶠ s in l, ∀ᵐ y ∂μ, ‖err s y‖ₑ ^ (2 : ℝ) ≤ bound y := by
    filter_upwards [hNear] with s hs
    filter_upwards [hBound] with y hy
    refine ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr ?_) (by norm_num)
    change ‖f s y - f t y‖ ≤ ‖((2 : ℝ) • m) y‖
    calc
      _ ≤ ‖f s y‖ + ‖f t y‖ := norm_sub_le _ _
      _ ≤ m y + m y := add_le_add (hy s hs) (hy t ht)
      _ ≤ _ := by
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          ← two_mul]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
  have hFin : (∫⁻ y, bound y ∂μ) ≠ (∞ : ℝ≥0∞) := by
    have hTwo : MemLp ((2 : ℝ) • m) 2 μ := hm.const_smul (2 : ℝ)
    simpa only [bound, ENNReal.toReal_ofNat] using (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hTwo.eLpNorm_lt_top).ne
  have hIntegrals : Tendsto (fun s => ∫⁻ y, ‖err s y‖ₑ ^ (2 : ℝ) ∂μ) l (𝓝 0) := by
    have hLimit : ∀ᵐ y ∂μ, Tendsto (fun s => ‖err s y‖ₑ ^ (2 : ℝ)) l (𝓝 (0 : ℝ≥0∞)) :=
      Filter.Eventually.of_forall fun y => by
        have hδ : Tendsto (fun s => err s y) l (𝓝 (0 : C)) := by
          simpa only [err, sub_self] using (hCont t ht y).tendsto.sub_const (f t y)
        simpa only [Function.comp_def, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
          ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto ‖(0 : C)‖ₑ).comp
            ((continuous_enorm.tendsto (0 : C)).comp hδ)
    have hM : ∀ᶠ s in l, AEMeasurable (fun y => ‖err s y‖ₑ ^ (2 : ℝ)) μ := by
      filter_upwards [hNear] with s hs
      letI : MeasurableSpace C := borel C
      letI : BorelSpace C := ⟨rfl⟩
      exact ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).measurable.comp
        continuous_enorm.measurable).comp_aemeasurable (hMeas s hs).aemeasurable
    simpa only [lintegral_zero] using
      tendsto_lintegral_filter_of_dominated_convergence' bound hM hDom hFin hLimit
  have hNorm : Tendsto (fun s => eLpNorm (err s) 2 μ) l (𝓝 0) := by
    have hRoot : Tendsto (fun s => (∫⁻ y, ‖err s y‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) l (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hIntegrals
    refine hRoot.congr' ?_
    filter_upwards [hNear] with s hs
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) (hMeas s hs), ENNReal.toReal_ofNat]
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' X (X t)).mpr
  refine hNorm.congr' ?_
  filter_upwards [hNear] with s hs
  exact eLpNorm_congr_ae ((Lp.coeFn_sub (X s) (X t)).symm.trans (hErr s hs)).symm

theorem makeThreeJets
    {B V : Type*} [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure B} [IsFiniteMeasure μ] (f : B → ℝ → V)
    (hreg : ∀ y : B, ∀ t > (1 : ℝ), ContDiffAt ℝ ∞ (f y) t ∧
       ContDiffAt ℝ ∞ (deriv (f y)) t ∧ ContinuousAt (deriv (deriv (f y))) t)
    (hmeas : ∀ t > (1 : ℝ), AEStronglyMeasurable (fun y => f y t) μ ∧
       AEStronglyMeasurable (fun y => deriv (f y) t) μ ∧
       AEStronglyMeasurable (fun y => deriv (deriv (f y)) t) μ)
    (hbd : ∀ a b : ℝ, 1 < a → a ≤ b → ∃ m : ℝ, ∀ t ∈ Icc a b, ∀ y : B,
      ‖f y t‖ ≤ m ∧ ‖deriv (f y) t‖ ≤ m ∧ ‖deriv (deriv (f y)) t‖ ≤ m) :
    ∃ X Y Z : ℝ → Lp V 2 μ, ∀ t > (1 : ℝ),
      HasDerivAt X (Y t) t ∧ HasDerivAt Y (Z t) t ∧ ContinuousAt Z t ∧
      (fun y => X t y) =ᵐ[μ] (fun y => f y t) ∧
      (fun y => Y t y) =ᵐ[μ] (fun y => deriv (f y) t) ∧
      (fun y => Z t y) =ᵐ[μ] (fun y => deriv (deriv (f y)) t) := by
  classical
  let f₀ := fun (t : ℝ) y => f y t
  let f₁ := fun (t : ℝ) y => deriv (f y) t
  let f₂ := fun (t : ℝ) y => deriv (deriv (f y)) t
  have hMem (t : ℝ) (ht : 1 < t) :
      MemLp (f₀ t) 2 μ ∧ MemLp (f₁ t) 2 μ ∧ MemLp (f₂ t) 2 μ := by
    obtain ⟨m,hm⟩ := hbd t t ht le_rfl
    have hb := hm t ⟨le_rfl,le_rfl⟩
    obtain ⟨h₀,h₁,h₂⟩ := hmeas t ht
    exact ⟨MemLp.of_bound h₀ m (Eventually.of_forall fun y => (hb y).1),
      MemLp.of_bound h₁ m (Eventually.of_forall fun y => (hb y).2.1),
      MemLp.of_bound h₂ m (Eventually.of_forall fun y => (hb y).2.2)⟩
  let X := fun t => if ht : 1 < t then (hMem t ht).1.toLp (f₀ t) else 0
  let Y := fun t => if ht : 1 < t then (hMem t ht).2.1.toLp (f₁ t) else 0
  let Z := fun t => if ht : 1 < t then (hMem t ht).2.2.toLp (f₂ t) else 0
  have hx (t : ℝ) (ht : 1 < t) : (fun y => X t y) =ᵐ[μ] f₀ t := by
    simpa only [X,dite_eq_left ht] using (hMem t ht).1.coeFn_toLp
  have hy (t : ℝ) (ht : 1 < t) : (fun y => Y t y) =ᵐ[μ] f₁ t := by
    simpa only [Y,dite_eq_left ht] using (hMem t ht).2.1.coeFn_toLp
  have hz (t : ℝ) (ht : 1 < t) : (fun y => Z t y) =ᵐ[μ] f₂ t := by
    simpa only [Z,dite_eq_left ht] using (hMem t ht).2.2.coeFn_toLp
  refine ⟨X,Y,Z,?_⟩
  intro t ht
  let a := (1+t)/2
  let b := t+1
  have ha : 1 < a := by dsimp [a]; linarith
  have hit : t ∈ Ioo a b := by constructor <;> dsimp [a,b] <;> linarith
  have hgt (s : ℝ) (hs : s ∈ Ioo a b) := ha.trans hs.1
  obtain ⟨m,hm⟩ := hbd a b ha (hit.1.trans hit.2).le
  have hcm : MemLp (fun _ : B => m) 2 μ := memLp_const _
  have hdf (s : ℝ) (hs : s ∈ Ioo a b) (y : B) : ContDiffAt ℝ ∞ (deriv (f y)) s :=
    (hreg y s (hgt s hs)).2.1
  have hb' (s : ℝ) (hs : s ∈ Ioo a b) := hm s ⟨hs.1.le,hs.2.le⟩
  refine ⟨?_,?_,?_,hx t ht,hy t ht,hz t ht⟩
  · refine dominated_strong_lp_derivative isOpen_Ioo (convex_Ioo a b)
      hcm f₀ f₁ X Y (fun s hs => hx s (hgt s hs)) (fun s hs => hy s (hgt s hs)) ?_ ?_ t hit
    · exact fun s hs y => ((hreg y s (hgt s hs)).1.differentiableAt (by simp)).hasDerivAt
    · exact Eventually.of_forall fun y s hs => (hb' s hs y).2.1
  · refine dominated_strong_lp_derivative isOpen_Ioo (convex_Ioo a b)
      hcm f₁ f₂ Y Z (fun s hs => hy s (hgt s hs)) (fun s hs => hz s (hgt s hs)) ?_ ?_ t hit
    · exact fun s hs y => ((hdf s hs y).differentiableAt (by simp)).hasDerivAt
    · exact Eventually.of_forall fun y s hs => (hb' s hs y).2.2
  · refine dominatedLPContinuous isOpen_Ioo hcm f₂ Z (fun s hs => hz s (hgt s hs)) ?_ ?_ t hit
    · exact fun s hs y => (hreg y s (hgt s hs)).2.2
    · exact Eventually.of_forall fun y s hs => (hb' s hs y).2.2

theorem actualSpaceTimeJets
    {B V : Type} [TopologicalSpace B] [ChartedSpace (Model 3) B] [IsManifold (𝓡 3) ∞ B]
    [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
    {μ : Measure B} [IsFiniteMeasure μ] (f : B → ℝ → V)
    (hs : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,V) ∞
      (fun z : B × ℝ => f z.1 z.2) {z | 1 < z.2})
    (hbd : ∀ a b : ℝ, 1 < a → a ≤ b → ∃ m : ℝ, ∀ t ∈ Icc a b, ∀ y : B,
      ‖f y t‖ ≤ m ∧ ‖deriv (f y) t‖ ≤ m ∧ ‖deriv (deriv (f y)) t‖ ≤ m) :
    ∃ X Y Z : ℝ → Lp V 2 μ, ∀ t > (1 : ℝ),
      HasDerivAt X (Y t) t ∧ HasDerivAt Y (Z t) t ∧ ContinuousAt Z t ∧
      (fun y => X t y) =ᵐ[μ] (fun y => f y t) ∧
      (fun y => Y t y) =ᵐ[μ] (fun y => deriv (f y) t) ∧
      (fun y => Z t y) =ᵐ[μ] (fun y => deriv (deriv (f y)) t) := by
  let D := {z : B × ℝ | 1 < z.2}
  have hD : IsOpen D := isOpen_lt continuous_const continuous_snd
  let f₁ := fun z : B × ℝ => deriv (f z.1) z.2
  let f₂ := fun z : B × ℝ => deriv (deriv (f z.1)) z.2
  let I := (𝓡 3).prod 𝓘(ℝ,ℝ)
  have h₁ : ContMDiffOn I 𝓘(ℝ,V) ∞ f₁ D := joint_time_derivative_smooth hs
  have h₂ : ContMDiffOn I 𝓘(ℝ,V) ∞ f₂ D := joint_time_derivative_smooth h₁
  have atTime {F : B × ℝ → V} (h : ContMDiffOn I 𝓘(ℝ,V) ∞ F D)
      (y : B) (t : ℝ) (ht : 1 < t) : ContDiffAt ℝ ∞ (fun s => F (y,s)) t := by
    have ha := (h (y,t) ht).contMDiffAt (hD.mem_nhds ht)
    have hb : ContMDiffAt 𝓘(ℝ,ℝ) I ∞ (fun s : ℝ => (y,s)) t :=
      contMDiffAt_const.prodMk contMDiffAt_id
    exact contMDiffAt_iff_contDiffAt.mp (ha.comp t hb)
  have atSpace {F : B × ℝ → V} (h : ContMDiffOn I 𝓘(ℝ,V) ∞ F D)
      (t : ℝ) (ht : 1 < t) : AEStronglyMeasurable (fun y => F (y,t)) μ := by
    have hi : ContMDiff (𝓡 3) I ∞ (fun z : B => (z,t)) := contMDiff_id.prodMk contMDiff_const
    have hc : Continuous (fun y : B => F (y,t)) := continuous_iff_continuousAt.mpr fun y =>
      (((h (y,t) ht).contMDiffAt (hD.mem_nhds ht)).comp y hi.contMDiffAt).continuousAt
    exact hc.aestronglyMeasurable
  refine makeThreeJets f ?_ ?_ hbd
  · exact fun y t ht => ⟨atTime hs y t ht, atTime h₁ y t ht, (atTime h₂ y t ht).continuousAt⟩
  · exact fun t ht => ⟨atSpace hs t ht,atSpace h₁ t ht,atSpace h₂ t ht⟩

def ExpectedSameReferenceOnBothActualWeightedEnds : Prop :=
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
  letI := G.ambientT2;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => -S.delta e;
  let μ := S.measure;
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
  S.GeometryConditions → S.EndWeightConditions (fun _ : Bool => True) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle),
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let μb := patchedConeMeasure Kb (ν : ℝ);
    let EndR := Lp C 2 μb;
    let EndH := FixedCone.H Kb (ν : ℝ);
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let H := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
    S.BoundaryIsFlat →
    ∀ (core : Core),
      let T := core.val.val;
      let read := fun (p : P) (x : ASDAdjoint.Fiber E p) =>
        (idColor (originalActualAdjointEndCoefficient E e p x) : C);
      ∃ u u₁ u₂ : ℝ → EndH, ∀ tm : Completion.PositiveTime, 1 < tm.val →
        let t := tm.val;
        HasDerivAt u (u₁ t) t ∧ HasDerivAt u₁ (u₂ t) t ∧ ContinuousAt u₂ t ∧
        ∃ v W R : EndH, (u t,v) ∈ H.graph ∧ (v,W) ∈ H.graph ∧
          inner ℝ (u t) W = ‖v‖^2 ∧
          R = W - u₂ t - (2 * κ e) • u₁ t - (κ e)^2 • u t ∧
          ∃ hp : ∀ y : B, off e (y.val,tm),
            let q := fun y : B => ASDGeometry.endPoint G e (y.val,tm) (hp y);
            ∀ᵐ y ∂μb,
              u t y = FixedCone.zeroFormInclusion (read (q y) (T (q y) 0)) ∧
              R y = FixedCone.zeroFormInclusion
                (read (q y) ((φ (q y))⁻¹ • Δ (fun p : P => φ p • T p) (q y) 0))

set_option maxHeartbeats 2000000 in
set_option pp.maxSteps 2200 in
theorem the_same_core_weighted_reference_enters_both_actual_angular_graphs :
    ExpectedSameReferenceOnBothActualWeightedEnds.{u} := by
  classical
  intro K disk ν omega S G P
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
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref cyl off C idColor Δ φ κ μ Core hGeom hWeight e U hU hRegion hν z₀
    Kb B μb EndR EndH A hA hreg H hFlat core T read
  letI : IsFiniteMeasure μb := patchedConeMeasure_isFinite Kb hν
  let J₀ : EndR →L[ℝ] EndH := FixedCone.zeroFormInclusion.compLpL 2 μb
  have hJ (f : EndR) : (fun y : B => J₀ f y) =ᵐ[μb] fun y => FixedCone.zeroFormInclusion (f y) :=
    ContinuousLinearMap.coeFn_compLpL FixedCone.zeroFormInclusion f
  let ι : EndR →ₗᵢ[ℝ] EndH := ⟨J₀.toLinearMap,by
    intro f
    change ‖J₀ f‖ = ‖f‖
    change (eLpNorm (fun y : B => J₀ f y) 2 μb).toReal = (eLpNorm (fun y : B => f y) 2 μb).toReal
    apply congrArg ENNReal.toReal
    exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (J₀ f)) (Lp.aestronglyMeasurable f)
      ((hJ f).mono fun y hy => (congrArg norm hy).trans (FixedCone.zeroFormInclusion_norm _))⟩
  have slab := actualSlab S hGeom hWeight e U hU hRegion hν z₀ ι hJ hFlat core
  let fallback : Completion.PositiveTime := ⟨1,show (0 : ℝ) < 1 from zero_lt_one⟩
  let coeff := fun (y : B) (s : ℝ) => nativeColorProjection
    (originalActualAdjointEndSection E e (fun p => T p 0) (y.val,selectedEndTime fallback s))
  have germ (tm : Completion.PositiveTime) (y : B) :
      let localCoeff := fun s : ℝ => nativeColorProjection
        (originalActualAdjointEndSection E e (fun p => T p 0) (y.val,selectedEndTime tm s))
      coeff y =ᶠ[𝓝 tm.val] localCoeff := by
    intro localCoeff
    filter_upwards [Ioi_mem_nhds (show 0 < tm.val from tm.property)] with s hs
    change 0 < s at hs
    simp only [coeff,localCoeff,selectedEndTime,dite_eq_left hs]
  have hbd : ∀ a b : ℝ, 1 < a → a ≤ b → ∃ m : ℝ, ∀ t ∈ Icc a b, ∀ y : B,
      ‖coeff y t‖ ≤ m ∧ ‖deriv (coeff y) t‖ ≤ m ∧ ‖deriv (deriv (coeff y)) t‖ ≤ m := by
    intro a b ha hab
    obtain ⟨m,_,hm⟩ := slab a b ha hab
    refine ⟨m,?_⟩
    intro t ht y
    let tm : Completion.PositiveTime := ⟨t,(zero_lt_one.trans ha).trans_le ht.1⟩
    obtain ⟨hp,sl,hs,hb,_⟩ := hm tm ht
    have hg := germ tm y
    change ‖coeff y tm.val‖ ≤ m ∧ ‖deriv (coeff y) tm.val‖ ≤ m ∧
      ‖deriv (deriv (coeff y)) tm.val‖ ≤ m
    rw [hg.eq_of_nhds, hg.deriv_eq, hg.deriv.deriv_eq]
    refine ⟨?_, (hb y).2.2.2.1, (hb y).2.2.2.2⟩
    have h0 := (hb y).1
    change ‖FixedCone.fieldCoordinates Kb (ν : ℝ) z₀ (FixedCone.nativeZeroForm Kb fun x => sl x) y‖ ≤ m at h0
    rw [FixedCone.nativeZeroForm_coordinates,FixedCone.zeroFormInclusion_norm] at h0
    exact (congrArg norm (hs y).2.2.1).trans_le h0
  have hT₀ : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T := core.val.property.1
  let input : B × ℝ → UnitS3 × Completion.PositiveTime :=
    fun z => (z.1.val, selectedEndTime fallback z.2)
  have hOff (z : B × ℝ) :
      ASDGeometry.openEndMap (d := disk) e (input z) ∉ range (Completion.surfaceMap disk) :=
    actual_boundary_input_off G e z.1 (selectedEndTime fallback z.2)
  let D : Set (B × ℝ) := {z | 1 < z.2}
  have hInput (z : B × ℝ) (hz : z ∈ D) :
      ContMDiffAt ((𝓡 3).prod 𝓘(ℝ,ℝ)) Completion.ambientEndModel ∞ input z := by
    have hi : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun y : B => (y.val : UnitS3)) :=
      contMDiff_subtype_val (U := KnotHolonomy.Family.KnotComplement.complementOpen Kb)
    have ht := selectedEndTime_smooth fallback (lt_trans zero_lt_one (show 1 < z.2 from hz))
    exact (hi.contMDiffAt.comp z contMDiffAt_fst).prodMk (ht.comp z contMDiffAt_snd)
  have hsmooth : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞
      (fun z : B × ℝ => coeff z.1 z.2) D := by
    have hσ := original_smooth_scalar_tensor_section E S.adjoint T hT₀
    intro z hz
    have hEnd := original_actual_adjoint_endSection_smooth E S.adjoint e (fun q => T q 0) hσ
      (input z) (hOff z)
    change ContMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,C) ∞
      (fun p : B × ℝ => nativeColorProjection
        (originalActualAdjointEndSection E e (fun q => T q 0) (input p))) D z
    exact (nativeColorProjection.contDiff.contMDiff.contMDiffAt.comp z
      (hEnd.comp z (hInput z hz))).contMDiffWithinAt
  obtain ⟨X,Y,Z,hjet⟩ := actualSpaceTimeJets (μ := μb) coeff hsmooth hbd
  refine ⟨J₀ ∘ X,J₀ ∘ Y,J₀ ∘ Z,?_⟩
  intro tm ht t
  obtain ⟨hX,hY,hZ,hx,hy,hz⟩ := hjet t ht
  refine ⟨J₀.hasFDerivAt.comp_hasDerivAt t hX, J₀.hasFDerivAt.comp_hasDerivAt t hY,
    (J₀.continuous.tendsto (Z t)).comp hZ,?_⟩
  obtain ⟨_,_,hm⟩ := slab t t ht le_rfl
  obtain ⟨hp,sl,hs,_,hf,hΔ,h1,hg,hg',henergy⟩ := hm tm ⟨le_rfl,le_rfl⟩
  have heq : hf.toLp (fun y : B => sl y) = X t := by
    apply Lp.ext
    filter_upwards [hf.coeFn_toLp,hx] with y hy' hx'
    exact hy'.trans (((germ tm y).eq_of_nhds.trans (hs y).2.2.1).symm.trans hx'.symm)
  rw [heq] at hg henergy
  let W := J₀ (hΔ.toLp _)
  let r := W - J₀ (Z t) - (2 * κ e) • J₀ (Y t) - (κ e)^2 • J₀ (X t)
  refine ⟨_, W, r, hg,hg',henergy,rfl,hp,?_⟩
  intro q
  filter_upwards [hx,hy,hz, hJ (X t),hJ (Y t),hJ (Z t),hJ (hΔ.toLp _),hΔ.coeFn_toLp,
    Lp.coeFn_sub (W - J₀ (Z t) - (2 * κ e) • J₀ (Y t)) ((κ e)^2 • J₀ (X t)),
    Lp.coeFn_sub (W - J₀ (Z t)) ((2 * κ e) • J₀ (Y t)),
    Lp.coeFn_sub W (J₀ (Z t)),
    Lp.coeFn_smul (2 * κ e) (J₀ (Y t)), Lp.coeFn_smul ((κ e)^2) (J₀ (X t))]
    with y x₀ x₁ x₂ hx₀ hx₁ hx₂ hw hw' hr hs₁ hs₂ hs₃ hs₄
  have hv : X t y = sl y := x₀.trans ((germ tm y).eq_of_nhds.trans (hs y).2.2.1)
  refine ⟨hx₀.trans (congrArg FixedCone.zeroFormInclusion (hv.trans (hs y).1)),?_⟩
  have hpde := (hs y).2.2.2.2
  simp only [Pi.sub_apply,Pi.smul_apply] at hr hs₁ hs₂ hs₃ hs₄
  change W y = _ at hw
  change r y = _
  dsimp only [r]
  have hyy : Y t y = _ := x₁.trans (germ tm y).deriv_eq
  have hzz : Z t y = _ := x₂.trans (germ tm y).deriv.deriv_eq
  have eW := hw.trans (congrArg FixedCone.zeroFormInclusion hw')
  have eZ := hx₂.trans (congrArg FixedCone.zeroFormInclusion hzz)
  have eY := hx₁.trans (congrArg FixedCone.zeroFormInclusion hyy)
  have eX := hx₀.trans (congrArg FixedCone.zeroFormInclusion hv)
  rw [eW,eZ,← map_sub FixedCone.zeroFormInclusion] at hs₂
  rw [eY,← map_smul FixedCone.zeroFormInclusion] at hs₃
  rw [eX,← map_smul FixedCone.zeroFormInclusion] at hs₄
  rw [hs₂,hs₃,← map_sub FixedCone.zeroFormInclusion] at hs₁
  rw [hs₁,hs₄,← map_sub FixedCone.zeroFormInclusion] at hr
  exact hr.trans (congrArg FixedCone.zeroFormInclusion hpde.symm)

open Lean in
run_cmd do
  let env ← getEnv
  let rows : List (Name × List (Name × Nat)) := [
    (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.bothShift, [(``KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian.actual_end_time_profile_has_its_native_product_hessian_and_negative_trace, 11),
      (``end_vector_pair_with_time, 9),
      (``physicalMetricFrameExpansion, 3),
      (``exponentialTimeSecondDerivative, 2)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.bothTime, [(``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.bothShift, 16),
      (``actual_end_time_field, 13),
      (``actual_end_section_time_derivative, 13)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.bothPointwise, [(``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.bothTime, 16),
      (``actual_product_spatial_contraction, 23),
      (``spatialLift_spatial_read, 7),
      (``substitute_weighted_read, 9)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.bothSplit, [(``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.bothPointwise, 22),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection.same_original_native_reference_spatial_scalar_jet_is_the_boundary_covariant_derivative, 11)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.actualSlab, [(``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.bothSplit, 17),
      (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.bothTime, 16),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDBoundedEndSlicesEnterTheActualTwoMinimalHessianGraphs.the_same_bounded_end_slices_have_their_actual_two_angular_graphs, 15),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDCoreJetsAreBoundedOnTheSameCompactPhysicalSlab.the_same_original_core_jets_are_uniformly_bounded_on_actual_compact_subsets, 10),
      (``KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection.same_original_native_reference_spatial_scalar_jet_is_the_boundary_covariant_derivative, 11),
      (``compact_ambient_slab, 7),
      (``actualEndFrame_metric, 10),
      (``spatialLift_spatial_read, 7)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.makeThreeJets, [(``dominated_strong_lp_derivative, 17),
      (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.dominatedLPContinuous, 12)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.actualSpaceTimeJets, [(``joint_time_derivative_smooth, 7),
      (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.makeThreeJets, 9)]),
    (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.the_same_core_weighted_reference_enters_both_actual_angular_graphs, [(``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.actualSlab, 17),
      (``KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs.actualSpaceTimeJets, 10),
      (``actual_boundary_input_off, 6),
      (``selectedEndTime_smooth, 3)])]
  for (decl,edges) in rows do
    let some (.thmInfo info) := env.find? decl | throwError "B3112 missing theorem {decl}"
    for (head, minimum) in edges do
      let some app := info.value.find? (fun e => e.getAppFn.isConstOf head && e.getAppNumArgs' ≥ minimum) |
        throwError "B3112 missing applied proof head {decl} {head} {minimum}"
      logInfo m!"B3112_ACTUAL_EDGE {decl} {head} argv={app.getAppNumArgs'}"
    let axs ← Lean.collectAxioms decl
    unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
      throwError "B3112 unexpected axioms {decl} {axs}"
    logInfo m!"B3112_STD3 {decl} {axs}"

#print axioms the_same_core_weighted_reference_enters_both_actual_angular_graphs
end KnotHolonomy.ProofExecution20261113.OriginalActualReferenceCoreEntersBothAngularGraphs
