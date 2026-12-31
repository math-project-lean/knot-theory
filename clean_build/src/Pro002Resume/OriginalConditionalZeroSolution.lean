import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
open Set Function Bundle MeasureTheory
open scoped Manifold ContDiff Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open private core_smul jetMap_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 10000

namespace Pro002Resume.OriginalConditionalZeroSolution

variable {K : KnotHolonomy.Unknotting.KnotType.Representative}
  {d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K} {ν : ℕ} {omega : ℝ}

private theorem zero_tensor_family {P : Type*} {V : P → Type*}
    [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
    (p : ℕ)
    (T : ∀ q, ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) (V q)) :
    (fun q => (0 : ℝ) • T q) = 0 := by
  funext q
  exact zero_smul ℝ (T q)

private theorem scaled_zero_tensor_family {P : Type*} {V : P → Type*}
    [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
    (p : ℕ) (phi : P → ℝ) :
    (fun q => phi q • (0 : ∀ q,
      ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) (V q)) q) = 0 := by
  funext q
  exact smul_zero (phi q)

/-- There is a literal zero tensor in every original finite-order core.
The witness from jetRange_zero is first multiplied by zero; vanishing in the
Lp quotient alone is never treated as pointwise vanishing. -/
theorem exists_literal_zero_core (S : ASDSetup.Raw d ν omega) (p k : ℕ) :
    ∃ b : ASDDomains.OrbifoldCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k,
      b.val.val = 0 ∧
      ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k b = 0 := by
  obtain ⟨a, _⟩ := AdjointCoreSubspace.jetRange_zero S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint p k
  refine ⟨core_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint p k 0 a, ?_, ?_⟩
  · exact @zero_tensor_family (ASDGeometry.Complement S.completion)
      (ASDAdjoint.Fiber S.bundle)
      (fun q => inferInstanceAs (NormedAddCommGroup
        (ASDAdjoint.AdjointFiber (S.bundle.Fiber q))))
      (fun q => inferInstanceAs (InnerProductSpace ℝ
        (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))) p a.val.val
  · simpa only [zero_smul] using
      jetMap_smul S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint p k 0 a

/-- For a literal zero core field, the actual nonlinear core connection is
the original reference connection. This does not assert the reference is ASD. -/
theorem original_core_connection_of_literal_zero
    (S : ASDSetup.Raw d ν omega) (m : ℕ)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (a : ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m) (ha : a.val.val = 0) :
    ASDClosedGraph.coreConnection S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m phi a = S.reference.val.val := by
  have hDiff : ASDClosedGraph.coreDifference S.bundle S.adjoint S.atlas
      S.metricData.metric S.measure S.reference S.nativeAdjoint m phi a = 0 := by
    change (fun q => phi q • a.val.val q) = 0
    rw [ha]
    exact @scaled_zero_tensor_family (ASDGeometry.Complement S.completion)
      (ASDAdjoint.Fiber S.bundle)
      (fun q => inferInstanceAs (NormedAddCommGroup
        (ASDAdjoint.AdjointFiber (S.bundle.Fiber q))))
      (fun q => inferInstanceAs (InnerProductSpace ℝ
        (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))) 1 phi
  ext σ q v
  simp only [ASDClosedGraph.coreConnection, hDiff, ASDAdjoint.addToConnection,
    CovariantDerivative.addOneForm]
  change S.reference.val.val σ q v + (0 : S.bundle.Fiber q) = S.reference.val.val σ q v
  exact add_zero _

/-- Conditional reducer for the actual original nonlinear graph. Both the
curvature representative and the ASD equation of the reference are explicit
inputs. Neither input is claimed to follow from an arbitrary original SOURCE. -/
theorem exists_zero_original_solution_of_reference_curvature
    (S : ASDSetup.Raw d ν omega) (m : ℕ) (F : ASDClosedGraph.TwoForm S.bundle)
    (hCurv : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (hASD : ∀ q : ASDGeometry.Complement S.completion,
      ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q = 0) :
    ∃ a : ASDClosedGraph.OriginalSolution S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m, a.val.val = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  obtain ⟨a, ha, hja⟩ := exists_literal_zero_core S 1 (m - 1)
  obtain ⟨b, hb, hjb⟩ := exists_literal_zero_core S 2 (m - 2)
  let aX := ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 (m - 1) a
  let bY := ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 2 (m - 2) b
  have hSol : ASDClosedGraph.IsSolution S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint m (fun _ => 1) aX := by
    refine ⟨bY, hjb, ?_⟩
    refine @subset_closure _ _ _ (aX,bY) ?_
    refine ⟨a,b,F,rfl,rfl,?_,?_⟩
    · rw [original_core_connection_of_literal_zero S m (fun _ => 1) a ha]
      exact hCurv
    · intro q
      simp only [hb, Pi.zero_apply, hASD q,
        ContinuousAlternatingMap.toContinuousMultilinearMap_zero]
      change (0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4)
        (ASDAdjoint.Fiber S.bundle q)) = (1 : ℝ)⁻¹ • 0
      exact (smul_zero (M := ℝ)
        (A := ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Model 4)
          (ASDAdjoint.Fiber S.bundle q)) ((1 : ℝ)⁻¹)).symm
  exact ⟨⟨aX,hSol⟩,hja⟩

/-- A zero completed original jet has the literal zero physical tensor for
any scalar weight, using the original PhysicalRealization predicate. -/
theorem zero_physical_realization (S : ASDSetup.Raw d ν omega) (p k : ℕ)
    (phi : ASDGeometry.Complement S.completion → ℝ)
    (x : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k) (hx : x.val = 0) :
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference.val.val S.nativeAdjoint p k phi x 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
  unfold ASDDomains.PhysicalRealization
  change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
    S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
    (0 : ASDAdjoint.CovariantTensor S.bundle p) q) =ᵐ[S.measure]
    fun q => phi q • x.val 0 q
  let z : Lp
    (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) p 0)
    2 S.measure := x.val (0 : Fin (k+1))
  have hz : z = 0 := by change x.val (0 : Fin (k+1)) = 0; rw [hx]; rfl
  have hzAE : (fun q => z q) =ᵐ[S.measure] fun _ => 0 := by
    rw [hz]
    exact Lp.coeFn_zero _ 2 S.measure
  change (fun q => CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel
    S.metricData.metric ASDDomains.coefficientBasis (fun _ => 1)
    (0 : ASDAdjoint.CovariantTensor S.bundle p) q) =ᵐ[S.measure]
      fun q => phi q • z q
  filter_upwards [hzAE] with q hq
  rw [hq, smul_zero]
  ext i
  simp only [CovariantWeakSobolev.weightedTensor, Pi.zero_apply,
    ContinuousMultilinearMap.zero_apply]
  simp

/-- The two actual V003 physical-realization binders can both be filled by
zero once an ASD reference is explicitly supplied. The curvature and ASD
premises remain present; no construction of such a reference is inferred. -/
theorem exists_zero_solution_and_both_original_physical_realizations
    (S : ASDSetup.Raw d ν omega) (F : ASDClosedGraph.TwoForm S.bundle)
    (hCurv : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val F)
    (hASD : ∀ q : ASDGeometry.Complement S.completion,
      ASDClosedGraph.selfDualPart S.bundle S.metricData.metric F q = 0) :
    ∃ A : S.Solution,
      ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 (S.order-1)
        (fun _ => 1) A.val 0 ∧
      ∃ aHigher : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 1 S.order,
        ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 1 S.order S.weight aHigher 0 := by
  obtain ⟨A,hA⟩ := exists_zero_original_solution_of_reference_curvature S S.order F hCurv hASD
  obtain ⟨aH,_,hJaH⟩ := exists_literal_zero_core S 1 S.order
  let aHigher := ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric
    S.measure S.reference.val.val S.nativeAdjoint 1 S.order aH
  exact ⟨A,zero_physical_realization S 1 (S.order-1) (fun _ => 1) A.val hA,
    aHigher,zero_physical_realization S 1 S.order S.weight aHigher hJaH⟩

end Pro002Resume.OriginalConditionalZeroSolution
