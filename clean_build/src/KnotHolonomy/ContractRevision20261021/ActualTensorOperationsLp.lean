import KnotHolonomy.ContractRevision20261020.NativeTensorTraceJets
import KnotHolonomy.ContractRevision20261020.NativeTensorReindexLp
import KnotHolonomy.ContractRevision20261021.PhysicalNormTransfer

/-!
UNVERIFIED E21 DRAFT. Actual metric trace and slot permutations have the same
physical tensor values as before. Pointwise scalar bounds are transferred to
E21 only after deriving E21 vector measurability from actual smooth geometry.
No equality of old and new vector eLpNorm is used. The trace estimate covers
every jet order, and both operations retain the original native derivative.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261021.ActualTensorOperationsLp
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceLast
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceCoordinates
open KnotHolonomy.ContractRevision20261020.NativeTensorTraceDerivative

section ScalarOnly
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 4)]
  {r : ℕ} (b : Module.Basis (Fin r) ℝ F)
  (g : SmoothMetric (n := 4) M) (A : CovariantDerivative (𝓡 4) F V)
  (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)

include hA in
/-- This auxiliary statement is strictly pointwise. It makes no claim about
measurability or any old-vector Lp seminorm. -/
theorem originalScalarTraceJet_norm_bound {p : ℕ}
    (T : CovariantSobolev.Tensor (n := 4) (V := V) (p+2))
    (hT : CovariantSobolev.SmoothTensor F T) (j : ℕ) (q : M) :
    ‖KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet
      F g A b (fun _ => 1) (nativeTensorTraceLast g T) j q‖ ≤
      2 * ‖KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet
        F g A b (fun _ => 1) T j q‖ := by
  induction j generalizing p with
  | zero =>
      have hzero (s : ℕ) (U : CovariantSobolev.Tensor (n := 4) (V := V) s) :
          KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet
              F g A b (fun _ => 1) U 0 =
            KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor
              F g b (fun _ => 1) U := by
        funext x
        apply PiLp.ext
        rintro ⟨index,out⟩
        simp only [KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet,
          KnotHolonomy.FullContracts20261013.CovariantWeakSobolev.weightedTensor,
          PiLp.toLp_apply, KnotHolonomy.FullContracts20261013.CovariantSobolev.jetAt,
          KnotHolonomy.FullContracts20261013.CovariantSobolev.iteratedCovariantJet,
          FiberBundle.extend_apply_self]
      rw [hzero, hzero]
      exact KnotHolonomy.ContractRevision20261020.NativeTensorTraceLp.nativeWeightedTensor_trace_norm_bound
        F b g T q
  | succ j ih =>
      have htrace := nativeTensorTraceLast_smooth g F b T hT
      have hderivative := nativeCovariantTensor_smooth F b g A hA T hT
      rw [← nativeWeightedJet_nativeCovariantTensor_norm F b g A hA
        (nativeTensorTraceLast g T) htrace (fun _ => 1) j q]
      rw [nativeCovariantTensor_trace F b g A T hT]
      calc
        _ ≤ 2 * ‖KnotHolonomy.FullContracts20261013.CovariantSobolev.weightedJet
            F g A b (fun _ => 1) (nativeCovariantTensor F g A T hT) j q‖ :=
          ih (nativeCovariantTensor F g A T hT) hderivative
        _ = _ := by rw [nativeWeightedJet_nativeCovariantTensor_norm F b g A hA T hT]
end ScalarOnly

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ ASDAdjoint.AdjointModel)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
local instance : MeasurableSpace (ASDGeometry.Complement G) :=
  borel (ASDGeometry.Complement G)

theorem actualWeightedJet_trace_eLpNorm_bound :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) (p+2)),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T → ∀ (j : ℕ) (s : ℝ≥0∞),
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ASDAdjoint.AdjointModel g A b (fun _ => 1) (nativeTensorTraceLast g T) j) s μ ≤
          2 * eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            ASDAdjoint.AdjointModel g A b (fun _ => 1) T j) s μ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro A hA p T hT j s
  have htrace := nativeTensorTraceLast_smooth g ASDAdjoint.AdjointModel b T hT
  have hmeas :=
    (KnotHolonomy.ContractRevision20261021.PhysicalNormTransfer.actualAdjoint_unweightedJet_measurable
      E J g b A hA p (nativeTensorTraceLast g T) htrace j).aestronglyMeasurable (μ := μ)
  have hpoint (q : ASDGeometry.Complement G) :
      ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
        ASDAdjoint.AdjointModel g A b (fun _ => 1) (nativeTensorTraceLast g T) j q‖ ≤
        2 * ‖KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ASDAdjoint.AdjointModel g A b (fun _ => 1) T j q‖ := by
    rw [KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      ASDAdjoint.AdjointModel g A b hA (fun _ => 1) (nativeTensorTraceLast g T) htrace j q,
      KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
        ASDAdjoint.AdjointModel g A b hA (fun _ => 1) T hT j q]
    exact originalScalarTraceJet_norm_bound ASDAdjoint.AdjointModel b g A hA T hT j q
  simpa only [ENNReal.ofReal_ofNat] using
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas (Eventually.of_forall hpoint) s

theorem actualWeightedJet_reindex_eLpNorm_eq :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : CovariantDerivative (𝓡 4) ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E)),
      CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
      ∀ {p s : ℕ} (e : Fin p ≃ Fin s)
        (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p),
        CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T → ∀ (j : ℕ) (exponent : ℝ≥0∞),
        eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
          ASDAdjoint.AdjointModel g A b (fun _ => 1) (nativeTensorReindex e T) j) exponent μ =
          eLpNorm (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet
            ASDAdjoint.AdjointModel g A b (fun _ => 1) T j) exponent μ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro A hA p s e T hT j exponent
  have hR := nativeTensorReindex_smooth ASDAdjoint.AdjointModel e T hT
  have hmR :=
    (KnotHolonomy.ContractRevision20261021.PhysicalNormTransfer.actualAdjoint_unweightedJet_measurable
      E J g b A hA s (nativeTensorReindex e T) hR j).aestronglyMeasurable (μ := μ)
  have hmT :=
    (KnotHolonomy.ContractRevision20261021.PhysicalNormTransfer.actualAdjoint_unweightedJet_measurable
      E J g b A hA p T hT j).aestronglyMeasurable (μ := μ)
  apply eLpNorm_congr_norm_ae hmR hmT
  apply Eventually.of_forall
  intro q
  rw [KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
    ASDAdjoint.AdjointModel g A b hA (fun _ => 1) (nativeTensorReindex e T) hR j q,
    KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet_norm_eq_original
      ASDAdjoint.AdjointModel g A b hA (fun _ => 1) T hT j q]
  exact nativeWeightedJet_reindex_norm ASDAdjoint.AdjointModel g A b (fun _ => 1) e T j q

#print axioms originalScalarTraceJet_norm_bound
#print axioms actualWeightedJet_trace_eLpNorm_bound
#print axioms actualWeightedJet_reindex_eLpNorm_eq
end KnotHolonomy.ContractRevision20261021.ActualTensorOperationsLp
