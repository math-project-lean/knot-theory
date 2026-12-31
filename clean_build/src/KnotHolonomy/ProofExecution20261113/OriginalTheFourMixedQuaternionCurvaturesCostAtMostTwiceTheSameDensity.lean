import KnotHolonomy.ProofExecution20261113.OriginalOneColourReadsBothTheEndColumnAndItsLiteralCartanCurvature
import KnotHolonomy.ProofExecution20261113.OriginalTheActualRepeatedEndSamplesPayOneCommonSeamBound
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm

noncomputable section

open Set Filter Function Manifold Bundle Matrix ContinuousLinearMap
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofExecution20261113
open B2853NativeDeterminantFrame

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 95000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000

open KnotHolonomy.Dots.Development.SingularAnalysis
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDNativeAdjointEndDerivativeUsesTheSameBoundaryHilbertConnection
open OriginalASDRegularSourcePRO002NativeEndFiberRead
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open scoped BigOperators InnerProductSpace
open private endSlice from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions

open OriginalOneColourReadsBothTheEndColumnAndItsLiteralCartanCurvature
open OriginalASDRegularSourcePRO002NativeEndTensorFrameNorm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces

namespace KnotHolonomy.ProofExecution20261113.OriginalTheFourMixedQuaternionCurvaturesCostAtMostTwiceTheSameDensity

universe u

private theorem mixed_sum_le_full
    (f : (Fin 2 → Fin 4) → ℝ) (hf : ∀ σ, 0 ≤ f σ) :
    (∑ j : Fin 4, f ![0, j]) ≤ ∑ σ : Fin 2 → Fin 4, f σ := by
  classical
  let row := fun j : Fin 4 => (![0, j] : Fin 2 → Fin 4)
  have hi : Injective row := by
    intro i j h
    exact congrFun h 1
  calc
    _ = ∑ σ ∈ Finset.univ.image row, f σ :=
      (Finset.sum_image (f := f) hi.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun σ _ _ => hf σ)

private theorem full_read_at
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (T : ASDClosedGraph.TwoForm S.bundle) (q : ASDGeometry.Complement S.completion) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    readOriginalFullCurvature S T q = CFCMetricReadout.originalTensorReadout
      (V := ASDAdjoint.Fiber S.bundle) (p := 2) ASDAdjoint.AdjointModel
      S.metricData.metric q ASDDomains.coefficientBasis (T q).toContinuousMultilinearMap := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  rw [congrFun (CFCMetricReadout.originalTensorReadout_full_value (p := 2)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis)
    (T q).toContinuousMultilinearMap]
  simp only [readOriginalFullCurvature, CovariantWeakSobolev.weightedTensor, one_mul]
  rfl

private theorem mixed_at_physical_point :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    S.GeometryConditions → 0 < (ν : ℝ) →
    let G := S.completion
    let E := S.bundle
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    ∀ (F : ASDClosedGraph.TwoForm E)
      (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk))
      (q : P), q = ASDGeometry.endPoint G side p hp →
      ∀ w : Fin 4 → TangentSpace (𝓡 4) q,
        (∀ i, HEq (w i) (actualEndMetricFrame S side p hp 1 i)) →
        ∀ curv : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ),
          (∀ j, ‖curv j‖ = ‖F q ![w 0, w j]‖) →
          ‖curv‖ ^ 2 ≤ 2 * (‖readOriginalFullCurvature S F q‖ ^ 2 / 2) := by
  classical
  intro Knot disk ν omega S side hG hν
  let G := S.completion
  let E := S.bundle
  let P := ASDGeometry.Complement G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  let _ : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  let _ : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  let _ : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  refine fun F p ht hp q hq => ?_
  subst q
  intro w hw curv hcurv
  let x := ASDGeometry.endPoint G side p hp
  let frame := actualEndMetricFrame S side p hp 1
  have heq (i : Fin 4) : w i = frame i := eq_of_heq (hw i)
  let f := fun σ : Fin 2 → Fin 4 => ‖F x (fun k => frame (σ k))‖ ^ 2
  have hrow (j : Fin 4) : ‖curv j‖ ^ 2 = f ![0, j] := by
    have hwj : (![w 0, w j] : Fin 2 → TangentSpace (𝓡 4) x) =
        fun k => frame ((![0, j] : Fin 2 → Fin 4) k) := by
      funext k
      fin_cases k
      · exact heq 0
      · exact heq j
    rw [hcurv j, hwj]
  have hfull : ‖readOriginalFullCurvature S F x‖ ^ 2 = ∑ σ, f σ := by
    rw [full_read_at S F x]
    exact (same_original_all_rank_end_frame_has_exact_native_energy_and_component_bounds
      S hG hν side p ht hp 1 2 (F x).toContinuousMultilinearMap).1
  calc
    ‖curv‖ ^ 2 = ∑ j : Fin 4, f ![0, j] := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl (fun j _ => hrow j)
    _ ≤ ∑ σ, f σ := mixed_sum_le_full f (fun _ => sq_nonneg _)
    _ = ‖readOriginalFullCurvature S F x‖ ^ 2 := hfull.symm
    _ = _ := by
      change _ = 2 * (‖readOriginalFullCurvature S F x‖ ^ 2 / 2)
      ring

theorem the_four_mixed_quaternion_curvatures_cost_at_most_twice_the_same_density :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    S.GeometryConditions → 0 < (ν : ℝ) →
    ∀ (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let G := S.completion
    let E := S.bundle
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let U := {q : P | ∃ r : Completion.PositiveTime,
      ∃ x : Complement (ASDGeometry.endKnot (K := Knot) side), q = endSlice G side r x}
    let Y := fun (q : P) (a : ASDAdjoint.Fiber E q) =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear E side q a)
    (∀ q ∈ U, ∀ a : ASDAdjoint.Fiber E q,
      ‖Y q a‖ = ‖a‖ ∧
      ‖ψ (SU2HilbertTrace.toMatrix (Y q a))‖ = ‖a‖ ∧
      ∀ M : Matrix2, (∀ s : E.Fiber q,
        op M (ASDReference.endCoefficient E side q s) =
          ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ a s)) →
        M = SU2HilbertTrace.toMatrix (Y q a)) ∧
    ∃ C : ASDConfiguration.SmoothSU2Connection E → ∀ p : P, TangentSpace (𝓡 4) p → Matrix2,
      (∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection E),
        A.val.val = CobordismPerturbations.coreConnection S α →
        ∀ (p : UnitS3 × Completion.PositiveTime)
          (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
          1 < p.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel p,
          let q := ASDGeometry.endPoint S.completion side p hp
          let V := ASDGeometry.endVector S.completion side p hp v
          C A q V =
            (S.boundary side).val (ASDGeometry.endBoundaryPoint S.completion side p hp)
              (ASDGeometry.endSpatialVector S.completion side p hp v) +
            SU2HilbertTrace.toMatrix (Y q (α.val.val q ![V]))) ∧
      ∀ (A : ASDConfiguration.SmoothSU2Connection E) (F : ASDClosedGraph.TwoForm E),
        ASDClosedGraph.CurvatureRepresents E A.val.val F →
        let I := 𝓘(ℝ, Model 4)
        ∀ (φ : Model 4 → P) (O : Set (Model 4)),
          IsOpen O → ContMDiffOn I (𝓡 4) ∞ φ O → MapsTo φ O U →
          (∀ y ∈ O, (mfderiv I (𝓡 4) φ y).IsInvertible) →
          ∀ z ∈ O, ∃ A₁ : Model 4 → Model 4 →L[ℝ] Matrix2,
            ContDiffAt ℝ ∞ A₁ z ∧
            (∀ᶠ y in 𝓝 z, ∀ v, A₁ y v = C A (φ y) (mfderiv I (𝓡 4) φ y v)) ∧
            (∀ v w : Model 4,
              matrixFormCurvature A₁ z v w =
                SU2HilbertTrace.toMatrix (Y (φ z)
                  (F (φ z) ![mfderiv I (𝓡 4) φ z v, mfderiv I (𝓡 4) φ z w]))) ∧
            ∀ (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
              (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
              φ z = ASDGeometry.endPoint G side p hp →
              ∀ u : Fin 4 → Model 4,
                (∀ i, HEq (mfderiv I (𝓡 4) φ z (u i)) (actualEndMetricFrame S side p hp 1 i)) →
                ∀ ρ : Quaternion ℝ →L[ℝ] Matrix2, (∀ q, ψ (ρ q) = q) →
                ∀ curv : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ),
                  (∀ j, ρ (curv j) = matrixFormCurvature A₁ z (u 0) (u j)) →
                  ‖curv‖ ^ 2 ≤ 2 * (‖readOriginalFullCurvature S F (φ z)‖ ^ 2 / 2) := by
  intro Knot disk ν omega S side hG hν ψ hψ
  let G := S.completion
  let E := S.bundle
  let P := ASDGeometry.Complement G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
  let _ : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
  let _ : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
  let _ : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional E q
  let _ : ∀ q : P, CompleteSpace (E.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace E q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
  let Y := fun (q : P) (a : ASDAdjoint.Fiber E q) =>
    AdjointModelIdentification.modelIdentification.val
      (originalActualAdjointEndCoefficientLinear E side q a)
  obtain ⟨hRead, C, hIncrement, hCartan⟩ :=
    one_colour_reads_both_the_end_column_and_its_literal_cartan_curvature S side hG ψ hψ
  refine ⟨hRead, C, hIncrement, ?_⟩
  intro A F hF I φ O hO hφ hInto hInv z hz
  obtain ⟨A₁, hSmooth, hNear, hvw⟩ := hCartan A F hF φ O hO hφ hInto hInv z hz
  refine ⟨A₁, hSmooth, hNear, hvw, ?_⟩
  intro p ht hp hq u hu ρ hρ curv hc
  let w := fun i => mfderiv I (𝓡 4) φ z (u i)
  refine mixed_at_physical_point S side hG hν F p ht hp (φ z) hq w hu curv ?_
  intro j
  let a := F (φ z) ![w 0, w j]
  have hmatrix : ρ (curv j) = SU2HilbertTrace.toMatrix (Y (φ z) a) :=
    (hc j).trans (hvw (u 0) (u j))
  have hj : curv j = ψ (SU2HilbertTrace.toMatrix (Y (φ z) a)) :=
    (hρ (curv j)).symm.trans (congrArg ψ hmatrix)
  exact (congrArg norm hj).trans (hRead (φ z) (hInto hz) a).2.1

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    S.GeometryConditions → 0 < (ν : ℝ) →
    ∀ (ψ : Matrix2 →L[ℝ] Quaternion ℝ),
    (∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
    let G := S.completion
    let E := S.bundle
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber E q
    letI : ∀ q : P, InnerProductSpace ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber E q
    letI : ∀ q : P, NormedSpace ℝ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber E q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (E.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower E q
    letI : ∀ q : P, FiniteDimensional ℂ (E.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional E q
    letI : ∀ q : P, CompleteSpace (E.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace E q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber E q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (E.Fiber q)))
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let U := {q : P | ∃ r : Completion.PositiveTime,
      ∃ x : Complement (ASDGeometry.endKnot (K := Knot) side), q = endSlice G side r x}
    let Y := fun (q : P) (a : ASDAdjoint.Fiber E q) =>
      AdjointModelIdentification.modelIdentification.val
        (originalActualAdjointEndCoefficientLinear E side q a)
    (∀ q ∈ U, ∀ a : ASDAdjoint.Fiber E q,
      ‖Y q a‖ = ‖a‖ ∧
      ‖ψ (SU2HilbertTrace.toMatrix (Y q a))‖ = ‖a‖ ∧
      ∀ M : Matrix2, (∀ s : E.Fiber q,
        op M (ASDReference.endCoefficient E side q s) =
          ASDReference.endCoefficient E side q (ASDAdjoint.AdjointFiber.toEnd _ a s)) →
        M = SU2HilbertTrace.toMatrix (Y q a)) ∧
    ∃ C : ASDConfiguration.SmoothSU2Connection E → ∀ p : P, TangentSpace (𝓡 4) p → Matrix2,
      (∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection E),
        A.val.val = CobordismPerturbations.coreConnection S α →
        ∀ (p : UnitS3 × Completion.PositiveTime)
          (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
          1 < p.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel p,
          let q := ASDGeometry.endPoint S.completion side p hp
          let V := ASDGeometry.endVector S.completion side p hp v
          C A q V =
            (S.boundary side).val (ASDGeometry.endBoundaryPoint S.completion side p hp)
              (ASDGeometry.endSpatialVector S.completion side p hp v) +
            SU2HilbertTrace.toMatrix (Y q (α.val.val q ![V]))) ∧
      ∀ (A : ASDConfiguration.SmoothSU2Connection E) (F : ASDClosedGraph.TwoForm E),
        ASDClosedGraph.CurvatureRepresents E A.val.val F →
        let I := 𝓘(ℝ, Model 4)
        ∀ (φ : Model 4 → P) (O : Set (Model 4)),
          IsOpen O → ContMDiffOn I (𝓡 4) ∞ φ O → MapsTo φ O U →
          (∀ y ∈ O, (mfderiv I (𝓡 4) φ y).IsInvertible) →
          ∀ z ∈ O, ∃ A₁ : Model 4 → Model 4 →L[ℝ] Matrix2,
            ContDiffAt ℝ ∞ A₁ z ∧
            (∀ᶠ y in 𝓝 z, ∀ v, A₁ y v = C A (φ y) (mfderiv I (𝓡 4) φ y v)) ∧
            (∀ v w : Model 4,
              matrixFormCurvature A₁ z v w =
                SU2HilbertTrace.toMatrix (Y (φ z)
                  (F (φ z) ![mfderiv I (𝓡 4) φ z v, mfderiv I (𝓡 4) φ z w]))) ∧
            ∀ (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
              (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
              φ z = ASDGeometry.endPoint G side p hp →
              ∀ u : Fin 4 → Model 4,
                (∀ i, HEq (mfderiv I (𝓡 4) φ z (u i)) (actualEndMetricFrame S side p hp 1 i)) →
                ∀ ρ : Quaternion ℝ →L[ℝ] Matrix2, (∀ q, ψ (ρ q) = q) →
                ∀ curv : PiLp 2 (fun _ : Fin 4 => Quaternion ℝ),
                  (∀ j, ρ (curv j) = matrixFormCurvature A₁ z (u 0) (u j)) →
                  ‖curv‖ ^ 2 ≤ 2 * (‖readOriginalFullCurvature S F (φ z)‖ ^ 2 / 2) := the_four_mixed_quaternion_curvatures_cost_at_most_twice_the_same_density.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheFourMixedQuaternionCurvaturesCostAtMostTwiceTheSameDensity
