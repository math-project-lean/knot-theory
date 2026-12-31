import KnotHolonomy.ProofExecution20261113.CFCMetricReadout
import KnotHolonomy.FullContracts20261013.ASDDomains
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Multilinear.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open Set Function Bundle Manifold Module MeasureTheory
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.CFCMetricReadout
open KnotHolonomy.ProofExecution20261113.PhysicalTangentMetric
open PhysicalTangent
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd do
  let e ← IO.getStderr
  e.putStrLn "B55:BEGIN:NOT_PASS"
  e.flush
namespace KnotHolonomy.ProofExecution20261113.AdjointTensorRealization
universe u

theorem originalTensorReadout_bijective :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (p : ℕ), Function.Bijective (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g q p
  classical
  let Bf : Module.Basis (Fin ASDDomains.coefficientDimension) ℝ (ASDAdjoint.Fiber E q) :=
    ASDDomains.coefficientBasis.map
      (CovariantSobolev.fiberCoordinates ASDAdjoint.AdjointModel (V := ASDAdjoint.Fiber E) q).symm.toLinearEquiv
  letI : FiniteDimensional ℝ (ASDAdjoint.Fiber E q) := Bf.finiteDimensional_of_finite
  let B : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) q) :=
    (originalMetricONB g q).toBasis.map (toNative g q)
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 4) q) := B.finiteDimensional_of_finite
  have hB (i : Fin 4) : B i = CovariantSobolev.metricFrame g q i := by
    simp [B, originalMetricONB_full_value]
  let f := originalFiberIsometry (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel q ASDDomains.coefficientBasis
  have hdim : Module.finrank ℝ (ASDAdjoint.Fiber E q) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension)) := by
    rw [Module.finrank_eq_card_basis Bf,
      Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin ASDDomains.coefficientDimension) ℝ).toBasis]
  have hsurj : Function.Surjective f := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hdim).mp
    exact f.injective
  constructor
  · intro T S h
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin p => B)
    intro a
    apply f.injective
    ext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p) => z (a, i)) h
    simpa [f, originalFiberIsometry, originalTensorReadout_full_value, hB] using hi
  · intro z
    let v : (Fin p → Fin 4) → ASDAdjoint.Fiber E q := fun a =>
      Classical.choose (hsurj (WithLp.toLp 2 (fun i => z (a, i))))
    have hv (a : Fin p → Fin 4) : f (v a) = WithLp.toLp 2 (fun i => z (a, i)) :=
      Classical.choose_spec (hsurj (WithLp.toLp 2 (fun i => z (a, i))))
    let c : Fin 4 → TangentSpace (𝓡 4) q →L[ℝ] ℝ := fun i =>
      LinearMap.toContinuousLinearMap (B.coord i)
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) :=
      ∑ a : Fin p → Fin 4, (ContinuousMultilinearMap.mkPiRing ℝ (Fin p) (v a)).compContinuousLinearMap (fun j => c (a j))
    have hcoord (i j : Fin 4) : c i (B j) = if j = i then 1 else 0 := by
      simp [c, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
    have hT (b : Fin p → Fin 4) : T (fun j => B (b j)) = v b := by
      simp only [T, ContinuousMultilinearMap.sum_apply,
        ContinuousMultilinearMap.compContinuousLinearMap_apply,
        ContinuousMultilinearMap.mkPiRing_apply, hcoord]
      calc
        _ = (∏ j : Fin p, if b j = b j then (1 : ℝ) else 0) • v b := by
          apply Finset.sum_eq_single b
          · intro a _ hab
            have hn : ∃ j, b j ≠ a j := by
              by_contra h
              apply hab
              funext j
              push_neg at h
              exact (h j).symm
            obtain ⟨j, hj⟩ := hn
            have hz : (∏ j : Fin p, if b j = a j then (1 : ℝ) else 0) = 0 := by
              apply Finset.prod_eq_zero (Finset.mem_univ j)
              simp [hj]
            simp [hz]
          · simp
        _ = v b := by simp
    refine ⟨T, ?_⟩
    ext x
    rcases x with ⟨a, i⟩
    have hi := congrArg (fun w : EuclideanSpace ℝ (Fin ASDDomains.coefficientDimension) => w i) (hv a)
    simpa [f, originalFiberIsometry, originalTensorReadout_full_value, ← hB, hT] using hi


run_cmd do
  let e ← IO.getStderr
  e.putStrLn "B55:BIJECTIVE_END:NOT_PASS"
  e.flush

def pointTensorOfReadout :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (p : ℕ), EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p) ≃ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g q p
  exact (LinearEquiv.ofBijective (originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) (originalTensorReadout_bijective E J g q p)).symm


run_cmd do
  let e ← IO.getStderr
  e.putStrLn "B55:POINT_INVERSE_DATA_END:NOT_PASS"
  e.flush

theorem pointTensorOfReadout_full_value :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (p : ℕ), pointTensorOfReadout E J g q p = (LinearEquiv.ofBijective (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) (originalTensorReadout_bijective E J g q p)).symm := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g q p
  rfl


theorem readout_pointTensor :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (p : ℕ), ∀ (z : EuclideanSpace ℝ (TensorHSReadout.Index 4 ASDDomains.coefficientDimension p)), (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) (pointTensorOfReadout E J g q p z) = z := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g q p z
  exact (LinearEquiv.ofBijective _ (originalTensorReadout_bijective E J g q p)).apply_symm_apply z


theorem pointTensor_readout :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G) (p : ℕ), ∀ (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber E q)), pointTensorOfReadout E J g q p ((CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) (p := p) ASDAdjoint.AdjointModel g q ASDDomains.coefficientBasis) T) = T := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g q p T
  exact (LinearEquiv.ofBijective _ (originalTensorReadout_bijective E J g q p)).symm_apply_apply T


def realizingTensor :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (phi : ASDGeometry.Complement G → ℝ), ASDDomains.Sobolev E J atlas g μ Aref Dref degree k → CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) degree := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k phi v q
  exact pointTensorOfReadout E J g q degree (phi q • (ASDDomains.zeroJet E J atlas g μ Aref Dref degree k v) q)


theorem realizingTensor_full_value :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (phi : ASDGeometry.Complement G → ℝ), realizingTensor E J atlas g μ Aref Dref degree k phi = fun (v : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k) (q : ASDGeometry.Complement G) => pointTensorOfReadout E J g q degree (phi q • (ASDDomains.zeroJet E J atlas g μ Aref Dref degree k v) q) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k phi
  rfl


run_cmd do
  let e ← IO.getStderr
  e.putStrLn "B55:PHYSICAL_REALIZATION_BEGIN:NOT_PASS"
  e.flush

theorem physicalRealization_realizingTensor :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (phi : ASDGeometry.Complement G → ℝ), ∀ (v : ASDDomains.Sobolev E J atlas g μ Aref Dref degree k), ASDDomains.PhysicalRealization E J atlas g μ Aref Dref degree k phi v (realizingTensor E J atlas g μ Aref Dref degree k phi v) := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k phi v
  apply Filter.Eventually.of_forall
  intro q
  have h := readout_pointTensor E J g q degree (phi q • (ASDDomains.zeroJet E J atlas g μ Aref Dref degree k v) q)
  simpa only [realizingTensor, CovariantWeakSobolev.weightedTensor,
    originalTensorReadout_full_value, one_mul] using h


theorem realizationGoal :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G) (Aref : E.NativeConnection) (Dref : ASDAdjoint.NativeAdjointConnection E J Aref) (degree k : ℕ) (phi : ASDGeometry.Complement G → ℝ), ASDDomains.RealizationGoal E J atlas g μ Aref Dref degree k phi := by
  intro K d G E J
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro ν omega atlas g μ Aref Dref degree k phi
  intro v
  exact ⟨realizingTensor E J atlas g μ Aref Dref degree k phi v,
    physicalRealization_realizingTensor E J atlas g μ Aref Dref degree k phi v⟩

run_cmd do
  let e ← IO.getStderr
  e.putStrLn "B55:SOURCE_EOF:NOT_PASS"
  e.flush
end KnotHolonomy.ProofExecution20261113.AdjointTensorRealization
