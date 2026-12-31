import KnotHolonomy.ProofExecution20261113.OriginalTheSameActualFiberReadRespectsTheAxisBracketAndQuarterTurn

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped _root_.Topology ContDiff Manifold Bundle Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 45000000
open scoped InnerProductSpace
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261113.AdjointModelIdentification
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2 coordinateMatrix)
open KnotHolonomy.ProofExecution20261113.OriginalTheSameActualFiberReadRespectsTheAxisBracketAndQuarterTurn

namespace KnotHolonomy.ProofExecution20261113.OriginalOneColorReadsBothPhysicalRowsAtTheSelectedAxis

universe u

theorem one_color_reads_both_physical_rows_at_the_selected_axis :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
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
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let φ := S.weight
    ∀ j : ASDAdjoint.CovariantTensor E 0,
      (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
      ∃ color : ∀ q : P, ASDAdjoint.Fiber E q ≃ₗ[ℝ] HilbertSU2,
        (∀ᵐ q ∂μ,
          toMatrix (color q (j q 0)) * toMatrix (color q (j q 0)) = -1 ∧
          ∀ b, ⟪color q (j q 0),color q b⟫_ℝ = ⟪j q 0,b⟫_ℝ) ∧
        (∀ (q : P) (x z : ASDAdjoint.Fiber E q),
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
          (∀ t : E.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (j q 0) t)) +
              (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))) →
          toMatrix (color q z) =
            ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (color q (j q 0)))) *
            toMatrix (color q x) *
            ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (color q (j q 0))))) ∧
        ∀ (q : P) (a b c d u v : ASDAdjoint.Fiber E q),
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
          let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
            op z t = op x (op y t) - op y (op x t)
          let C := fun (b c : HilbertSU2) => adjoint (toActual b) c
          isC a b u → isC c d v →
          color q (φ q • (u - v)) =
            φ q • (C (color q a) (color q b) - C (color q c) (color q d)) := by
  intro K disk ν omega S W P E μ φ j hj
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  obtain ⟨color, hcolor⟩ :=
    the_same_actual_fiber_read_respects_the_axis_bracket_and_quarter_turn S
  refine ⟨color, ?_, ?_, ?_⟩
  · filter_upwards [hj] with q hq
    exact ⟨(hcolor q).2.1 (j q 0) hq, (hcolor q).1 (j q 0)⟩
  · intro q x z op h
    exact (hcolor q).2.2.2 (j q 0) x z h
  · intro q a b c d u v op isC C hu hv
    have h₁ : color q u = C (color q a) (color q b) :=
      (hcolor q).2.2.1 a b u hu
    have h₂ : color q v = C (color q c) (color q d) :=
      (hcolor q).2.2.1 c d v hv
    rw [map_smul, map_sub, h₁, h₂]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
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
    let E := S.bundle
    letI : MeasurableSpace P := borel P
    let μ := S.measure
    let φ := S.weight
    ∀ j : ASDAdjoint.CovariantTensor E 0,
      (∀ᵐ q ∂μ, ‖j q 0‖ = 1) →
      ∃ color : ∀ q : P, ASDAdjoint.Fiber E q ≃ₗ[ℝ] HilbertSU2,
        (∀ᵐ q ∂μ,
          toMatrix (color q (j q 0)) * toMatrix (color q (j q 0)) = -1 ∧
          ∀ b, ⟪color q (j q 0),color q b⟫_ℝ = ⟪j q 0,b⟫_ℝ) ∧
        (∀ (q : P) (x z : ASDAdjoint.Fiber E q),
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
          (∀ t : E.Fiber q, (2 : ℂ) • op z t =
            (op x t - op x (op (j q 0) t)) +
              (op (j q 0) (op x t) - op (j q 0) (op x (op (j q 0) t)))) →
          toMatrix (color q z) =
            ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) + toMatrix (color q (j q 0)))) *
            toMatrix (color q x) *
            ((Real.sqrt 2)⁻¹ • ((1 : Matrix2) - toMatrix (color q (j q 0))))) ∧
        ∀ (q : P) (a b c d u v : ASDAdjoint.Fiber E q),
          let op := ASDAdjoint.AdjointFiber.toEnd (E.Fiber q)
          let isC := fun x y z : ASDAdjoint.Fiber E q => ∀ t : E.Fiber q,
            op z t = op x (op y t) - op y (op x t)
          let C := fun (b c : HilbertSU2) => adjoint (toActual b) c
          isC a b u → isC c d v →
          color q (φ q • (u - v)) =
            φ q • (C (color q a) (color q b) - C (color q c) (color q d)) := one_color_reads_both_physical_rows_at_the_selected_axis.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneColorReadsBothPhysicalRowsAtTheSelectedAxis
