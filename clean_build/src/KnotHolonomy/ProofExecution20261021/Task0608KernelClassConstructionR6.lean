import KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionPartBR1

noncomputable section

set_option Elab.async false
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unreachableTactic true
set_option linter.unusedTactic true

namespace KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstruction

section PQ_Contract_16
open Set
open Function
open Filter
open _root_.Topology
open Manifold
open MeasureTheory
open Bundle
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open scoped BigOperators
open scoped ENNReal
open scoped NNReal
open scoped Manifold
open scoped ContDiff
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
run_cmd do
  liftM <| IO.FS.createDirAll "temp"
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_BEFORE_22_actual_weak_exact_zero_class\n"

#n6cc_no_info in
theorem actual_weak_exact_zero_class :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
 (hgeometry : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
 (hframes : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
 (hnu : 0 < nu),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
 (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
 simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
  boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
let P0 := actualComplementReferencePaths K b
let rho := complementFlatHolonomy K A hA hAr hflat b
let Z := adjointBundleCore D P0 rho
∀ (f : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2) (hf : NativeMemL2 K nu z0 (nativeZeroForm K f))
 (Neta : NativeField K) (hNeta : NativeMemL2 K nu z0 Neta)
 (F : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Neta),
 (∀ᵐ p ∂patchedConeMeasure K nu, (Neta p).1 = 0) →
 _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarGraph.kphi_scalar_physical_weak_gradient
 K hnu z0 A hA hAr f (fun p => (Neta p).2) →
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Neta F = 0
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actual_weak_exact_zero_class
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_AFTER_22_actual_weak_exact_zero_class\n"

end PQ_Contract_16

section PQ_Contract_17
universe uCCFrames
open Set
open Function
open Filter
open _root_.Topology
open Manifold
open MeasureTheory
open Bundle
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
open scoped BigOperators
open scoped ENNReal
open scoped NNReal
open scoped Manifold
open scoped ContDiff
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_BEFORE_23_actual_native_to_chosen_frame_constant_on_patch\n"

#n6cc_no_info in
theorem actual_native_to_chosen_frame_constant_on_patch :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (b : Complement K)
    {κ : Type uCCFrames}
    (D : SimplyConnectedOpenCover (Complement K) κ)
    (a : κ → Complement K)
    (hsub : ∀ i, D.baseSet i ⊆ (complementSimplyConnectedOpenCover K).baseSet (a i)),
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
    let Cpar := complementParallelCover K A hA hreg hflat
    let Upar := complementParallelFrame K A hA hreg hflat
    let hUpar := complementParallelFrame_mdifferentiableAt K A hA hreg hflat
    let hPDEpar := complementParallelFrame_mvfderiv K A hA hreg hflat
    let P0 := actualComplementReferencePaths K b
    let R := transportedLocalFrame (E := ComplementCoordinates)
      Cpar A Upar hUpar hPDEpar D P0
    ∀ i : κ, ∃ B : SU2, ∀ x : Complement K, x ∈ D.baseSet i →
      complementTransportedFrame K A hA hreg hflat b (a i) x = R i x * B
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actual_native_to_chosen_frame_constant_on_patch
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_AFTER_23_actual_native_to_chosen_frame_constant_on_patch\n"

end PQ_Contract_17

section PQ_Contract_18
open Set
open Function
open Filter
open _root_.Topology
open Manifold
open MeasureTheory
open Bundle
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
open scoped BigOperators
open scoped ENNReal
open scoped NNReal
open scoped Manifold
open scoped ContDiff
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_BEFORE_24_actual_fixed_native_common_q\n"

#n6cc_no_info in
theorem actual_fixed_native_common_q :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
  (A : TangentMatrixForm (𝓡 3) (M := Complement K))
  (hA : ∀ p v, A p v ∈ su2)
  (hreg : kphiNativeCanonicalRegularity K A)
  (hflat : ∀ p, complementCurvature K A p = 0)
  (b : Complement K)
  (Rgeom : Complement K → ℝ)
  (hgeom : ∀ p : Complement K,
    0 < Rgeom p ∧ Metric.closedBall (0 : NativeWL1R3) (Rgeom p) ⊆
      kphiNativeCenteredPatch K z0 p)
  (S : Set (Complement K)),
  ∀ (u : H K nu)
    (hu : (u, 0) ∈ (minimalHessian K hnu z0 A hA hreg).graph),
  ∃ (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq),
    toH K nu z0 Nq hNq =
      u - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu u ∧
    (∀ᵐ p ∂patchedConeMeasure K nu, (Nq p).1 = 0) ∧
    (∀ c : S,
      let p := c.val
      let R := Rgeom p
      let a := kphiNativeCoefficients K z0 A hA hreg hflat b p Nq
      let μR : Measure NativeWL1R3 := volume.restrict (Metric.ball (0 : NativeWL1R3) R)
      let e : Fin 3 → NativeWL1R3 := fun i =>
        (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
      (∀ i : Fin 3, AEStronglyMeasurable (a i) μR ∧
        Integrable (fun x => ‖a i x‖ ^ 2) μR) ∧
      (∀ (i j : Fin 3) (φ : NativeWL1R3 → ℝ) (v : NativeWL1HSU2),
        ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
        tsupport φ ⊆ Metric.ball (0 : NativeWL1R3) R →
        (∫ x, inner ℝ (a j x) v * fderiv ℝ φ x (e i) ∂μR) =
          (∫ x, inner ℝ (a i x) v * fderiv ℝ φ x (e j) ∂μR)))
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actual_fixed_native_common_q
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_AFTER_24_actual_fixed_native_common_q\n"

end PQ_Contract_18

section PQ_Contract_19
open Set
open Function
open Filter
open _root_.Topology
open Manifold
open MeasureTheory
open Bundle
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open scoped BigOperators
open scoped ENNReal
open scoped NNReal
open scoped Manifold
open scoped ContDiff
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_BEFORE_25_actual_class_zero_global_localPotential\n"

#n6cc_no_info in
theorem actual_class_zero_global_localPotential :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
 (hgeometry : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D)
 (hframes : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe)
 (hnu : 0 < nu),
∀ (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq) (F : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq),
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq F = 0 →
 ∃ f : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2, _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.localPotential K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq f
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actual_class_zero_global_localPotential
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_AFTER_25_actual_class_zero_global_localPotential\n"

end PQ_Contract_19

section PQ_Contract_20
open Set
open Function
open Filter
open _root_.Topology
open Manifold
open MeasureTheory
open Bundle
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofContracts20261013.ConeSpatial
open KnotHolonomy.FullContracts20261013.AnalyticDomains
open KnotHolonomy.FullContracts20261013.IndexContracts
open scoped BigOperators
open scoped ENNReal
open scoped NNReal
open scoped Manifold
open scoped ContDiff
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_BEFORE_26_actual_scalar_H0_equivalence\n"

#n6cc_no_info in
theorem actual_scalar_H0_equivalence :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
let Expected_cp133_ActualFixedGeometry
    (K : Representative) (z0 : Circle) (Rgeom : Complement K → ℝ)
    (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) : Prop := (
  S.Countable ∧
  (∀ p : Complement K,
    0 < Rgeom p ∧
    Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) (Rgeom p) ⊆
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredPatch K z0 p) ∧
  (∀ i : S,
    let p := i.val
    let R := Rgeom p
    let r := R / 2
    let κ := fun q : Complement K =>
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeActualCE
        (complementCoordinates K z0 q)
    let U := (complementSimplyConnectedOpenCover K).baseSet
      ((complementSimplyConnectedOpenCover K).indexAt p)
    let W :=
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ⁻¹'
        Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R
    0 < r ∧ r < R ∧
    D.baseSet i =
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ⁻¹'
        Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r ∧
    p ∈ D.baseSet i ∧ D.baseSet i ⊆ W ∧ IsOpen W ∧ IsSimplyConnected W ∧
    IsCompact
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ⁻¹'
        Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R) ∧
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ⁻¹'
      Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R) ⊆ U ∧
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p ''
      D.baseSet i = Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r ∧
    (∀ x ∈ Metric.closedBall (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R,
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p x ∈ U ∧
      κ (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p x) =
        x + κ p) ∧
    (∀ q : Complement K,
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 p
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 p q) = q)) ∧
  (∀ i j : S, ∀ q : Complement K,
    _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 i.val q =
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 j.val q +
        (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 j.val -
          _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeChartCenter K z0 i.val)) ∧
  (∀ t : Finset S, t.Nonempty → (⋂ i ∈ t, D.baseSet i).Nonempty →
    IsSimplyConnected (⋂ i ∈ t, D.baseSet i))
)
let Expected_cp133_ActualWeakPrimitive
    (r : ℝ) (a : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) (Q : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2) : Prop := (
  let μ := volume.restrict (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r)
  let e : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 := fun k =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
  AEStronglyMeasurable Q μ ∧ Integrable (fun x => ‖Q x‖ ^ 2) μ ∧
  ∀ (k : Fin 3) (φ : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ) (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
    ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) r →
    (∫ x, inner ℝ (Q x) v * fderiv ℝ φ x (e k) ∂μ) =
      -(∫ x, inner ℝ (a k x) v * φ x ∂μ)
)
let Expected_cp133_ActualGlobalNativeWitness
    (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
    (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) : Prop := (
  _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 Nq hNq =
    u - _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu u ∧
  (∀ᵐ p ∂patchedConeMeasure K nu, (Nq p).1 = 0) ∧
  ∀ i : S,
    let R := Rgeom i.val
    let a :=
      _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients
        K z0 A hA hreg hflat b i.val Nq
    let μ := volume.restrict (Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R)
    let e : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 := fun k =>
      (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) k
    (∀ k : Fin 3, AEStronglyMeasurable (a k) μ ∧
      Integrable (fun x => ‖a k x‖ ^ 2) μ) ∧
    (∀ (k l : Fin 3) (φ : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → ℝ) (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
      ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3) R →
      (∫ x, inner ℝ (a l x) v * fderiv ℝ φ x (e k) ∂μ) =
        (∫ x, inner ℝ (a k x) v * fderiv ℝ φ x (e l) ∂μ))
)
let Expected_cp133_ActualFixedFrames
    (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (S : Set (Complement K)) (D : SimplyConnectedOpenCover (Complement K) S)
    (B : S → SU2) : Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let Cpar := complementParallelCover K A hA hAr hflat
  let Upar := complementParallelFrame K A hA hAr hflat
  let hUpar := complementParallelFrame_mdifferentiableAt K A hA hAr hflat
  let hPDEpar := complementParallelFrame_mvfderiv K A hA hAr hflat
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let R := transportedLocalFrame (E := ComplementCoordinates)
    Cpar A Upar hUpar hPDEpar D P0
  (∀ i : S, D.baseSet i ⊆ (complementSimplyConnectedOpenCover K).baseSet
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val)) ∧
  (∀ (i : S) (p : Complement K), p ∈ D.baseSet i →
    complementTransportedFrame K A hA hAr hflat b
      (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val) p = R i p * B i) ∧
  (∀ (i j : S) (p : Complement K),
    representationTransition D P0 rho i j p = (R j p)⁻¹ * R i p ∧
    (adjointBundleCore D P0 rho).coordChange i j p =
      (adjointLinear ((R j p)⁻¹ * R i p)).toContinuousLinearMap ∧
    ∀ v : su2, (adjointBundleCore D P0 rho).coordChange i j p v =
      adjointLinear ((R j p)⁻¹ * R i p) v)
)
let Expected_cp133_Realizes
    (normalize : Bool) (K : Representative) (nu : ℝ) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
    (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (B : S → SU2)
    (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) :
    let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
        (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
      simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
        boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
    _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr → Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let P0 := actualComplementReferencePaths K b
  let rho := complementFlatHolonomy K A hA hAr hflat b
  let Z := adjointBundleCore D P0 rho
  let J := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
  fun c =>
    ∃ (Nq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
      (hNq : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nq),
      Expected_cp133_ActualGlobalNativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u ∧
      ∃ Q : S → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2,
        (∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
          (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients
            K z0 A hA hreg hflat b i.val Nq) (Q i)) ∧
        (normalize = true → ∀ i : S,
          _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.ballMean
            (Rgeom i.val / 2) (Q i) = 0) ∧
        ∃ qhat : S → Complement K → su2,
          (∀ i : S, qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
            (fun p => J
              (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
                (B i : Matrix2)
                (Q i
                  (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates
                    K z0 i.val p))))) ∧
          ∃ hshift : ∀ i j : S, IsLocallyConstant
              (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
                _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.primitiveShift Z qhat i j x.val),
            _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalDeRhamToGroupH1
              K A hA hAr hflat b P0 c =
            groupCohomology.H1π (adjointRep rho)
              (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.primitiveMonodromyCocycle
                D P0 rho qhat hshift)
)
let Expected_cp133_ActualForwardClassGoal
    (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K) : Prop := (
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
  ∃ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S),
    Expected_cp133_ActualFixedGeometry K z0 Rgeom S D ∧
    ∃ Bframe : S → SU2,
      Expected_cp133_ActualFixedFrames K A hA hreg hflat b S D Bframe ∧
      ∃ L : T.ker →ₗ[ℝ]
          _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr,
        (∀ u : T.ker,
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) (L u)) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          Expected_cp133_Realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
        (∀ (u : T.ker)
          (B : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalClosedOneForms K A hA)
          (NB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K)
          (hNB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 NB),
          (∀ (p : Complement K) (v : TangentSpace (𝓡 3) p),
            _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual
              ((NB p).2 v) = B.val p v) →
          _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 NB hNB =
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) -
              _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
                K nu (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) →
          L u =
            (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalExactOneForms
              K A hA hAr).mkQ B)
)
let Expected_cp133_ClosedActualForwardClassGoal : Prop := (
  ∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K),
    Expected_cp133_ActualForwardClassGoal K hnu z0 A hA hreg hflat b
)

let CR3 : Type := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1R3
let CHS : Type := _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2
let ExpectedWeakFamily (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K) : Type :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 Σ Q : S → CR3 → CHS,
  { qhat : S → Complement K → su2 //
   (∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
    (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq) (Q i)) ∧
   (∀ i : S, qhat i =ᵐ[(patchedConeMeasure K nu).restrict (D.baseSet i)]
    (fun p => toActual (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction (Bframe i : Matrix2)
     (Q i (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCenteredCoordinates K z0 i.val p))))) ∧
   (∀ i j : S, IsLocallyConstant (fun x : ↥(Z.baseSet i ∩ Z.baseSet j) =>
    primitiveShift Z qhat i j x.val)) }
let ExpectedFamilyClass (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (F : ExpectedWeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq) :
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 ComplementOriginalNativeDeRhamH1 K A hA hAr) :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 (complementOriginalNativeDeRhamEquivGroupH1 K A hA hAr hflat b P0).symm
  (groupCohomology.H1π (adjointRep rho)
   (primitiveMonodromyCocycle D P0 rho F.2.val F.2.property.2.2))
let ExpectedGlobalLocalPotential (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (f : Complement K → CHS) : Prop :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 AEStronglyMeasurable f (patchedConeMeasure K nu) ∧
 ∀ i : S, Expected_cp133_ActualWeakPrimitive (Rgeom i.val / 2)
  (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCoefficients K z0 A hA hreg hflat b i.val Nq)
  (fun x => _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeGaugeAction
 ((complementTransportedFrame K A hA hAr hflat b
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePatchIndex K i.val)
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x) : Matrix2)⁻¹)
 (f (_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativePsi K z0 i.val x)))

let ExpectedParallelScalar (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) :
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  groupCohomology.H0 (adjointRep (complementFlatHolonomy K A hA hAr hflat b)) →
   Complement K → CHS) :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 fun a p => _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.gaugeIsometry
  (complementFlatTransport K A hA hAr hflat (P0 p))
  (toActual.symm (((groupCohomology.H0Iso (adjointRep rho)).toLinearEquiv a).val))
let ExpectedH0FromSmoothScalar (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (sigma : ConeSmoothSection K CHS) :
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  let rho := complementFlatHolonomy K A hA hAr hflat b
  toActual (sigma b) ∈ (adjointRep rho).ρ.invariants → groupCohomology.H0 (adjointRep rho)) :=
 let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
   (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
   simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
     boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
 letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
 let P0 := actualComplementReferencePaths K b
 let rho := complementFlatHolonomy K A hA hAr hflat b
 let Z := adjointBundleCore D P0 rho

 fun hinv => (groupCohomology.H0Iso (adjointRep rho)).toLinearEquiv.symm
  ⟨toActual (sigma b), hinv⟩

∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)),
  _root_.KnotHolonomy.FullContracts20261013.IndexContracts.SpatialClosureAt m hm nu hnu →
  ∀ z₀ : Circle,
    let K := targetRepresentative m
    let b := targetBasepoint m
    let P : H K (nu : ℝ) →ₗ[ℝ] H K (nu : ℝ) :=
      (KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
        K (nu : ℝ)).toLinearMap
    let SB : Submodule ℝ (H K (nu : ℝ)) :=
      (_root_.KnotHolonomy.FullContracts20261013.AnalyticDomains.BaselineAt m hm nu hnu z₀).ker ⊓
        LinearMap.ker (P - LinearMap.id)
    let rhoB := complementFlatHolonomy K (targetBaseline m hm).form
      (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth
      (targetBaseline m hm).flat b
    Nonempty (SB ≃ₗ[ℝ] groupCohomology.H0 (adjointRep rhoB)) ∧
    ∀ lambda : birthTargetResidueInterval m,
      birthTargetLowerResidue m < lambda.val →
      let SF : Submodule ℝ (H K (nu : ℝ)) :=
        (_root_.KnotHolonomy.ProofContracts20261013.ConeSpatial.MinimalAt m hm nu hnu z₀ lambda).ker ⊓
          LinearMap.ker (P - LinearMap.id)
      let SR : Submodule ℝ (H K (nu : ℝ)) :=
        (_root_.KnotHolonomy.FullContracts20261013.AnalyticDomains.ReferenceAt m hm nu hnu z₀ lambda).ker ⊓
          LinearMap.ker (P - LinearMap.id)
      let rhoF := complementFlatHolonomy K (targetFullResidueForm m hm lambda)
        (targetFullResidueForm_mem_su2 m hm lambda)
        (targetFullResidueForm_contMDiff m hm lambda)
        (fun x => targetFullNativeForm_flat m hm
          (targetFullResidueParameter m hm lambda) x) b
      let rhoR := complementFlatHolonomy K (targetReferenceForm m hm lambda.val)
        (targetReferenceForm_mem_su2 m hm lambda.val)
        (targetReferenceForm_contMDiff m hm lambda.val)
        (targetReferenceForm_flat m hm lambda.val) b
      Nonempty (SF ≃ₗ[ℝ] groupCohomology.H0 (adjointRep rhoF)) ∧
      Nonempty (SR ≃ₗ[ℝ] groupCohomology.H0 (adjointRep rhoR))
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actual_scalar_H0_equivalence
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_AFTER_26_actual_scalar_H0_equivalence\n"

end PQ_Contract_20

section PQ_Contract_21
open Set
open Function
open Filter
open _root_.Topology
open Manifold
open MeasureTheory
open Bundle
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofContracts20261013.ConeSpatial
open KnotHolonomy.FullContracts20261013.AnalyticDomains
open KnotHolonomy.FullContracts20261013.IndexContracts
open scoped BigOperators
open scoped ENNReal
open scoped NNReal
open scoped Manifold
open scoped ContDiff
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_BEFORE_27_actualParallelScalar_representative\n"

#n6cc_no_info in
theorem actualParallelScalar_representative :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
(A : TangentMatrixForm (𝓡 3) (M := Complement K))
(hA : ∀ p v, A p v ∈ su2)
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
let ρ := complementFlatHolonomy K A hA hAr hflat b
∀ a : groupCohomology.H0 (adjointRep ρ),
  ∃ (σ : ConeSmoothSection K HilbertSU2)
    (hσ : NativeMemL2 K nu z0 (nativeZeroForm K σ))
    (hinv : toActual (σ b) ∈ (adjointRep ρ).ρ.invariants),
    (∀ p, σ p = actualParallelScalar K nu z0 A hA hreg hflat b Rgeom S D Bframe a p) ∧
    (∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0) ∧
    (∀ p, ‖σ p‖ = ‖toActual.symm
      (((groupCohomology.H0Iso (adjointRep ρ)).toLinearEquiv a).val)‖) ∧
    toH K nu z0 (nativeZeroForm K σ) hσ ∈
      (minimalHessian K hnu z0 A hA hreg).ker ⊓
        LinearMap.ker
          ((KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
            K nu).toLinearMap - LinearMap.id) ∧
    actualH0FromSmoothScalar K nu z0 A hA hreg hflat b Rgeom S D Bframe σ hinv = a
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actualParallelScalar_representative
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_AFTER_27_actualParallelScalar_representative\n"

end PQ_Contract_21

section PQ_Contract_22
open Set
open Function
open Filter
open _root_.Topology
open Manifold
open MeasureTheory
open Bundle
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.ProofContracts20261013.ConeSpatial
open KnotHolonomy.FullContracts20261013.AnalyticDomains
open KnotHolonomy.FullContracts20261013.IndexContracts
open scoped BigOperators
open scoped ENNReal
open scoped NNReal
open scoped Manifold
open scoped ContDiff
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_BEFORE_28_actual_scalar_H0_equivalence_basepoint\n"

#n6cc_no_info in
theorem actual_scalar_H0_equivalence_basepoint :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (K : Representative) {nu : ℝ} (hnu : 0 < nu) (z0 : Circle)
(A : TangentMatrixForm (𝓡 3) (M := Complement K))
(hA : ∀ p v, A p v ∈ su2)
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
(hgeom : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry
  K z0 Rgeom S D),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
let ρ := complementFlatHolonomy K A hA hAr hflat b
∃ e : ↥((minimalHessian K hnu z0 A hA hreg).ker ⊓
    LinearMap.ker
      ((KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
        K nu).toLinearMap - LinearMap.id)) ≃ₗ[ℝ] groupCohomology.H0 (adjointRep ρ),
  ∀ (u : ↥((minimalHessian K hnu z0 A hA hreg).ker ⊓
    LinearMap.ker
      ((KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH
        K nu).toLinearMap - LinearMap.id)))
    (σ : ConeSmoothSection K HilbertSU2)
    (hparallel : ∀ p, hilbertNativeAdjointConnection (𝓡 3) A hA σ p = 0)
    (hσ : NativeMemL2 K nu z0 (nativeZeroForm K σ))
    (hσu : toH K nu z0 (nativeZeroForm K σ) hσ = (u : H K nu))
    (hinv : toActual (σ b) ∈ (adjointRep ρ).ρ.invariants),
    e u = actualH0FromSmoothScalar K nu z0 A hA hreg hflat b Rgeom S D Bframe σ hinv
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actual_scalar_H0_equivalence_basepoint
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_AFTER_28_actual_scalar_H0_equivalence_basepoint\n"

end PQ_Contract_22


meta section
private def n6ccQ6CPostSourceCommandObserver (ownerName : Lean.Name) :
    Lean.Elab.Command.Linter where
  name := `n6ccQ6CPostSourceCommandObserver
  run := fun stx => do
    let currentOwner := (← Lean.getEnv).header.mainModule
    if currentOwner != ownerName then
      return
    let phase ← liftM <| IO.FS.readFile "temp/Task0608CCQ6C_COMMAND_LAST.txt"
    if phase != "N6CCQ6C_SOURCE_EOF_BEFORE_EXPECTED\n" then
      return
    let preview := String.ofList ((stx.reprint.getD "").toList.take 120)
    liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_POST_SOURCE_LAST.txt"
      (toString stx.getKind ++ "\n" ++ reprStr (stx.getPos?) ++ "\n" ++ preview ++ "\n")
run_cmd do
  let ownerName := (← Lean.getEnv).header.mainModule
  let phase ← liftM <| IO.FS.readFile "temp/Task0608CCQ6C_COMMAND_LAST.txt"
  let phaseByteCount : Nat := phase.toUTF8.size
  liftM <| Lean.Elab.Command.addLinter (n6ccQ6CPostSourceCommandObserver ownerName)
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_POST_SOURCE_REGISTRATION.txt"
    ("ownerName=" ++ toString ownerName ++ "\nphase_utf8_bytes=" ++
      toString phaseByteCount ++ "\nphase_begin\n" ++ phase ++ "phase_end\n")
end

run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6C_COMMAND_LAST.txt" "N6CCQ6C_SOURCE_EOF_BEFORE_EXPECTED\n"

end KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstruction
