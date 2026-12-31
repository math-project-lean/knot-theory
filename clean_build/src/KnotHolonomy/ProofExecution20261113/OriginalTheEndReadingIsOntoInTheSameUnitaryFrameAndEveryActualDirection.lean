import KnotHolonomy.ProofExecution20261113.OriginalOneConstantEndSectionReadsAllFourPhysicalDirections
import KnotHolonomy.ProofExecution20261113.OriginalOneFixedQuaternionReadIsIsometricOnAllFourActualEndRows

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 24000
set_option maxHeartbeats 100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Filter Function Bundle Manifold
open scoped Topology Manifold BigOperators ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open SphereIntegration SingularAnalysis ManifoldConnections GaugeGeometry
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002NativeEndMetricFrame
open OriginalOneConstantEndSectionReadsAllFourPhysicalDirections
open private literal_action from
  KnotHolonomy.ProofExecution20261113.OriginalOneFixedQuaternionReadIsIsometricOnAllFourActualEndRows
open private model_action from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedEndMatricesActOnTheirActualAdjointFibers

namespace KnotHolonomy.ProofExecution20261113.OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection

universe u

theorem the_end_reading_is_onto_in_the_same_unitary_frame_and_every_actual_direction :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (_hG : S.GeometryConditions) (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) e p ∉ Set.range (Completion.surfaceMap disk)),
    let q := ASDGeometry.endPoint G e p hp
    let y := ASDGeometry.endBoundaryPoint G e p hp
    let R := originalActualAdjointEndCoefficientLinear E e
    let L := actualEndMetricFrame S e p hp 1
    let B : Fin 4 → Matrix2 := Fin.cons 0 (fun j =>
      (S.boundary e).val y (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y j))
    let m := fun a : ASDAdjoint.AdjointModel =>
      SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val a)
    (∀ a : ASDAdjoint.AdjointModel, ∃ σ : ASDAdjoint.Section E,
      ASDAdjoint.SmoothSection E J σ ∧
      (∀ᶠ q' in 𝓝 q, R q' (σ q') = a) ∧
      ∀ k : Fin 4, m (R q (S.nativeAdjoint.val σ q (L k))) = B k * m a - m a * B k) ∧
    Function.Surjective (fun γ : ASDAdjoint.Section E => R q (γ q)) ∧
    ∃ A : E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
      (∀ v : E.Fiber q, A v = ASDReference.endCoefficient E e q v) ∧
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (R q (γ q)) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd _ (γ q) v) := by
  intro K disk ν omega S
  let G := S.completion
  let E := S.bundle
  let J := S.adjoint
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  dsimp only
  intro hG e p ht hp
  let q := ASDGeometry.endPoint G e p hp
  let R := originalActualAdjointEndCoefficientLinear E e
  have hsections := one_constant_end_section_reads_all_four_physical_directions S hG e p ht hp
  refine ⟨hsections, ?_, ?_⟩
  · intro a
    obtain ⟨σ, _, hgerm, _⟩ := hsections a
    exact ⟨σ, hgerm.self_of_nhds⟩
  obtain ⟨A, hA⟩ := original_actual_end_framing_is_unitary E e p hp
  refine ⟨A, hA, ?_⟩
  intro γ v
  let t := R q (γ q)
  let x := ASDReference.endCoefficient E e q v
  let M := SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val t)
  have hM : ASDAdjoint.modelMatrix t = M :=
    (AdjointModelIdentification.modelIdentification_full_value t).symm
  calc
    ASDAdjoint.AdjointFiber.toEnd _ t (A v) =
        ASDAdjoint.AdjointFiber.toEnd _ t x :=
      congrArg (fun z => ASDAdjoint.AdjointFiber.toEnd _ t z) (hA v)
    _ = WithLp.toLp 2 (fun i => ∑ j : Fin 2, M i j * x j) :=
      model_action t M hM x
    _ = ASDReference.endCoefficient E e q (ASDAdjoint.AdjointFiber.toEnd _ (γ q) v) :=
      literal_action E e p hp (γ q) v
    _ = A (ASDAdjoint.AdjointFiber.toEnd _ (γ q) v) := (hA _).symm

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let E := S.bundle
    let J := S.adjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    ∀ (_hG : S.GeometryConditions) (e : Bool) (p : UnitS3 × Completion.PositiveTime)
      (_ht : 1 < p.2.val)
      (hp : ASDGeometry.openEndMap (d := disk) e p ∉ Set.range (Completion.surfaceMap disk)),
    let q := ASDGeometry.endPoint G e p hp
    let y := ASDGeometry.endBoundaryPoint G e p hp
    let R := originalActualAdjointEndCoefficientLinear E e
    let L := actualEndMetricFrame S e p hp 1
    let B : Fin 4 → Matrix2 := Fin.cons 0 (fun j =>
      (S.boundary e).val y (patchedConeFrame (ASDGeometry.endKnot (K := K) e) (ν : ℝ) 1 y j))
    let m := fun a : ASDAdjoint.AdjointModel =>
      SU2HilbertTrace.toMatrix (AdjointModelIdentification.modelIdentification.val a)
    (∀ a : ASDAdjoint.AdjointModel, ∃ σ : ASDAdjoint.Section E,
      ASDAdjoint.SmoothSection E J σ ∧
      (∀ᶠ q' in 𝓝 q, R q' (σ q') = a) ∧
      ∀ k : Fin 4, m (R q (S.nativeAdjoint.val σ q (L k))) = B k * m a - m a * B k) ∧
    Function.Surjective (fun γ : ASDAdjoint.Section E => R q (γ q)) ∧
    ∃ A : E.Fiber q ≃ₗᵢ[ℂ] SU2Model,
      (∀ v : E.Fiber q, A v = ASDReference.endCoefficient E e q v) ∧
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (R q (γ q)) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd _ (γ q) v) := the_end_reading_is_onto_in_the_same_unitary_frame_and_every_actual_direction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheEndReadingIsOntoInTheSameUnitaryFrameAndEveryActualDirection
