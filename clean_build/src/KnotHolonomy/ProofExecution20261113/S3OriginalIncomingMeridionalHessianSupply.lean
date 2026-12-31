import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.FullContracts20261013.ASDGeometry
import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.S3ActualIncomingUnknotComplexCoordinate
import KnotHolonomy.ProofExecution20261113.NativeComplexMeridianFlatConnection
import KnotHolonomy.ProofExecution20261113.NativeMeridianArgumentOriginalBoundaryCollar

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option debug.skipKernelTC false

attribute [local instance]
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixAddCommGroup
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixModule
  KnotHolonomy.Dots.Development.BoundaryTransport.boundaryMatrixTopology
  LieRing.ofAssociativeRing

namespace KnotHolonomy.ProofExecution20261113.S3OriginalIncomingMeridionalHessianSupply

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B704:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_c296b3e16bc7_B704_BOUNDARIES.log" .append (fun out => out.putStrLn message)

run_cmd recordBoundary "BEGIN"

set_option linter.unusedTactic false in
theorem the_original_round_incoming_connection_supplies_its_actual_end_hessian_and_weight :
  ∀ (Kout : Representative),
  ∀ (ν : ℕ) (hν : 0 < (ν : ℝ)) (ell : ℕ) (z₀ : Circle) (a b omega : ℝ),
    0 < a → a < b → b < 1 / 2 → omega ∈ Icc a b →
    max (1 / (b-a)) (1 / boundaryGap a b) < (ν : ℝ) →
    (ν : ℝ) * omega = (ell : ℝ) →
  let K := ASDGeometry.endKnot (K := Kout) false;
  let zeta := fun p : Complement K => (p.val.val 2 : ℂ) + (p.val.val 3 : ℂ) * Complex.I;
    ∃ A : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K,
    (∀ p : Complement K, zeta p ≠ 0) ∧
    (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
      A.val p v = (-omega * ((zeta p)⁻¹ * mvfderiv (𝓡 3) zeta p v).im) •
        KnotHolonomy.Analysis.SU2AngularConnection.H) ∧
    (∀ p : Complement K, complementCurvature K A.val p = 0) ∧
    KnotHolonomy.FullContracts20261013.BoundaryModel.NormalForm K ν ell A ∧
    (∀ Aout : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection
      (ASDGeometry.endKnot (K := Kout) true),
      ∃ B : ASDReference.BoundaryConnections (K := Kout), B false = A ∧ B true = Aout) ∧
    let T := minimalHessian K hν z₀ A.val A.property.1 A.property.2;
    let L := KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K (ν : ℝ);
    let cartan := referenceStabilizerH K hν z₀;
    T.adjoint = T ∧
    maximalHessian K hν z₀ A.val A.property.1 A.property.2 = T ∧
    IsCompactOperator (nativeGraphValue K hν z₀ A.val A.property.1 A.property.2) ∧
    (∀ u v : L, (u, v) ∈ T.graph ↔ (u, v) ∈ nativeWeakHessianGraph K hν z₀ A.val A.property.1 A.property.2) ∧
    cartan ≠ 0 ∧
    (∃ h : cartan ∈ T.domain, T ⟨cartan, h⟩ = 0) ∧
    ∃ η : ℝ, 0 < η ∧
      (∀ u : T.domain,
        (∀ z : T.domain, T z = 0 → inner ℝ (u : L) (z : L) = 0) →
        η * ‖(u : L)‖ ≤ ‖T u‖) ∧
      (∀ cap : ℝ, 0 < cap →
        let δ := min (η / 4) (cap / 2);
        0 < δ ∧ δ < η / 2 ∧ δ < cap)
:= by
  intro Kout ν hν ell z₀ a b omega ha hab hb hInterval hThreshold hFrequency K zeta
  let complexNormal (p : EuclideanSpace ℝ (Fin 4)) : ℂ :=
    (p 2 : ℂ) + (p 3 : ℂ) * Complex.I
  let sphereZeta (p : S3) : ℂ := complexNormal p.val
  let phase (s : Circle) : ℂ :=
    complexNormal (KnotHolonomy.Family.KnotNormalFrame.unitNormal K s)
  obtain ⟨hRoundSmooth, hZero, hPhaseSmooth, hUnitPhase, hTube, _⟩ :=
    S3ActualIncomingUnknotComplexCoordinate.the_original_round_incoming_unknot_has_the_positive_complex_normal_and_its_actual_tube_phase
  have hRestrictedSmooth : ContMDiff (𝓡 3) 𝓘(ℝ,ℂ) ∞ zeta := by
    have hInclusion : ContMDiff (𝓡 3) (𝓡 3) ∞ ((↑) : Complement K → S3) :=
      contMDiff_subtype_val
    have hRound : ContMDiff (𝓡 3) 𝓘(ℝ,ℂ) ∞ sphereZeta := hRoundSmooth
    exact hRound.comp hInclusion
  have hNonzero (p : Complement K) : zeta p ≠ 0 := by
    intro hz
    exact point_not_mem_image p ((hZero p.val).mp hz)
  have hPhaseNonzero (s : Circle) : phase s ≠ 0 := by
    intro hz
    have hnorm : ‖phase s‖ = 1 := (hUnitPhase s).1
    rw [hz, norm_zero] at hnorm
    norm_num at hnorm
  run_tac do liftM (recordBoundary "B701_ORIGINAL_COMPLEX_COORDINATE_AND_SAME_TUBE_PHASE")
  obtain ⟨_, A, _, hAValue, hAFlat⟩ :=
    NativeComplexMeridianFlatConnection.the_native_meridian_argument_constructs_the_original_diagonal_flat_connection
      K zeta hRestrictedSmooth hNonzero omega
  run_tac do liftM (recordBoundary "B702_ONE_ACTUAL_INCOMING_CONNECTION_WITH_LITERAL_VALUE")
  have hBoundary :=
    NativeMeridianArgumentOriginalBoundaryCollar.the_same_meridian_argument_has_the_original_native_and_compatible_boundary_forms
      K sphereZeta phase hRoundSmooth hPhaseSmooth hPhaseNonzero hNonzero
      (fun s v => (hTube s v).1) omega A hAValue
  have hNormal : BoundaryModel.NormalForm K ν ell A :=
    (hBoundary.2.2.2 ν ell hFrequency).2
  run_tac do liftM (recordBoundary "B703_ORIGINAL_COMPATIBLE_NORMAL_FORM_FOR_SAME_CONNECTION")
  let coefficient (p : Complement K) (v : TangentSpace (𝓡 3) p) : ℝ :=
    -omega * ((zeta p)⁻¹ * mvfderiv (𝓡 3) zeta p v).im
  have hHessian :=
    NativeBoundaryNormalFormDescentAndHessian.the_actual_boundary_normal_form_supplies_the_native_diagonal_hessian_gap
      K hν ell z₀ a b omega ha hab hb hInterval hThreshold hFrequency A hNormal coefficient hAValue
  run_tac do liftM (recordBoundary "B697_ORIGINAL_HESSIAN_CARTAN_GAP_AND_POSITIVE_WEIGHT")
  refine ⟨A, hNonzero, hAValue, hAFlat, hNormal, ?_, hHessian⟩
  intro Aout
  let B : ASDReference.BoundaryConnections (K := Kout) :=
    fun s => Bool.rec (motive := fun t =>
      KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection
        (ASDGeometry.endKnot (K := Kout) t)) A Aout s
  exact ⟨B, rfl, rfl⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S3OriginalIncomingMeridionalHessianSupply
