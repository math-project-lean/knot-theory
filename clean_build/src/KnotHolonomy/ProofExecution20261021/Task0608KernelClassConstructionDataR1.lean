import KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementationR1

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

section PQ_Data_classOfNative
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
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_BEFORE_00_classOfNative\n"

#n6cc_no_info in
noncomputable def classOfNative :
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
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (hF : Nonempty (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq)),
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  ComplementOriginalNativeDeRhamH1 K A hA hAr)
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.classOfNative

run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_AFTER_00_classOfNative\n"

run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_BEFORE_01_classOfNative_implementation_value_rfl\n"

#n6cc_no_info in
theorem classOfNative_implementation_value_rfl :
(@classOfNative : (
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
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (hF : Nonempty (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq)),
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  ComplementOriginalNativeDeRhamH1 K A hA hAr)
)) =
(@KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.classOfNative : (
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
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (hF : Nonempty (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq)),
 (let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  ComplementOriginalNativeDeRhamH1 K A hA hAr)
))
 := rfl
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_AFTER_01_classOfNative_implementation_value_rfl\n"

end PQ_Data_classOfNative

section PQ_Data_actualParallelScalar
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
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_BEFORE_02_actualParallelScalar\n"

#n6cc_no_info in
noncomputable def actualParallelScalar :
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
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
groupCohomology.H0 (adjointRep (complementFlatHolonomy K A hA hAr hflat b)) →
  (Complement K → HilbertSU2)
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actualParallelScalar

run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_AFTER_02_actualParallelScalar\n"

run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_BEFORE_03_actualParallelScalar_implementation_value_rfl\n"

#n6cc_no_info in
theorem actualParallelScalar_implementation_value_rfl :
(@actualParallelScalar : (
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
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
groupCohomology.H0 (adjointRep (complementFlatHolonomy K A hA hAr hflat b)) →
  (Complement K → HilbertSU2)
)) =
(@KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actualParallelScalar : (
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
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
groupCohomology.H0 (adjointRep (complementFlatHolonomy K A hA hAr hflat b)) →
  (Complement K → HilbertSU2)
))
 := rfl
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_AFTER_03_actualParallelScalar_implementation_value_rfl\n"

end PQ_Data_actualParallelScalar

section PQ_Data_actualH0FromSmoothScalar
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
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_BEFORE_04_actualH0FromSmoothScalar\n"

#n6cc_no_info in
noncomputable def actualH0FromSmoothScalar :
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
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
(σ : ConeSmoothSection K HilbertSU2),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
let ρ := complementFlatHolonomy K A hA hAr hflat b
toActual (σ b) ∈ (adjointRep ρ).ρ.invariants → groupCohomology.H0 (adjointRep ρ)
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actualH0FromSmoothScalar

run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_AFTER_04_actualH0FromSmoothScalar\n"

run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_BEFORE_05_actualH0FromSmoothScalar_implementation_value_rfl\n"

#n6cc_no_info in
theorem actualH0FromSmoothScalar_implementation_value_rfl :
(@actualH0FromSmoothScalar : (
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
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
(σ : ConeSmoothSection K HilbertSU2),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
let ρ := complementFlatHolonomy K A hA hAr hflat b
toActual (σ b) ∈ (adjointRep ρ).ρ.invariants → groupCohomology.H0 (adjointRep ρ)
)) =
(@KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actualH0FromSmoothScalar : (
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
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
(σ : ConeSmoothSection K HilbertSU2),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
let ρ := complementFlatHolonomy K A hA hAr hflat b
toActual (σ b) ∈ (adjointRep ρ).ρ.invariants → groupCohomology.H0 (adjointRep ρ)
))
 := rfl
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_AFTER_05_actualH0FromSmoothScalar_implementation_value_rfl\n"

end PQ_Data_actualH0FromSmoothScalar

section PQ_Contract_14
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
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_BEFORE_20_classOfNative_value_rfl\n"

#n6cc_no_info in
theorem classOfNative_value_rfl :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
@classOfNative =
 (fun (K : Representative) (nu : ℝ) (z0 : Circle)
 (A : TangentMatrixForm (𝓡 3) (M := Complement K))
 (hA : ∀ p v, A p v ∈ su2)
 (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
 (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
 (Rgeom : Complement K → ℝ) (S : Set (Complement K))
 (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) (Nq : NativeField K)
 (hF : Nonempty (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq)) =>
  _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq (Classical.choice hF))
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.classOfNative_value_rfl
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_AFTER_20_classOfNative_value_rfl\n"

end PQ_Contract_14

section PQ_Contract_23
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
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_BEFORE_29_actualParallelScalar_value_rfl\n"

#n6cc_no_info in
theorem actualParallelScalar_value_rfl :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
(@actualParallelScalar :
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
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
groupCohomology.H0 (adjointRep (complementFlatHolonomy K A hA hAr hflat b)) →
  (Complement K → HilbertSU2)
) = (
fun (K : Representative) (nu : ℝ) (z0 : Circle)
(A : TangentMatrixForm (𝓡 3) (M := Complement K))
(hA : ∀ p v, A p v ∈ su2)
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2) =>
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
let ρ := complementFlatHolonomy K A hA hAr hflat b
fun a p => gaugeIsometry
  (complementFlatTransport K A hA hAr hflat (actualComplementReferencePaths K b p))
  (toActual.symm (((groupCohomology.H0Iso (adjointRep ρ)).toLinearEquiv a).val))
)
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actualParallelScalar_value_rfl
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_AFTER_29_actualParallelScalar_value_rfl\n"

end PQ_Contract_23

section PQ_Contract_24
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
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_BEFORE_30_actualH0FromSmoothScalar_value_rfl\n"

#n6cc_no_info in
theorem actualH0FromSmoothScalar_value_rfl :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
(@actualH0FromSmoothScalar :
∀ (K : Representative) (nu : ℝ) (z0 : Circle)
(A : TangentMatrixForm (𝓡 3) (M := Complement K))
(hA : ∀ p v, A p v ∈ su2)
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
(σ : ConeSmoothSection K HilbertSU2),
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
let ρ := complementFlatHolonomy K A hA hAr hflat b
toActual (σ b) ∈ (adjointRep ρ).ρ.invariants → groupCohomology.H0 (adjointRep ρ)
) = (
fun (K : Representative) (nu : ℝ) (z0 : Circle)
(A : TangentMatrixForm (𝓡 3) (M := Complement K))
(hA : ∀ p v, A p v ∈ su2)
(hreg : kphiNativeCanonicalRegularity K A)
(hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K)
(Rgeom : Complement K → ℝ) (S : Set (Complement K))
(D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2)
(σ : ConeSmoothSection K HilbertSU2) =>
let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
  simpa only [kphiNativeCanonicalRegularity, boundaryMatrixAddCommGroup,
    boundaryMatrixModule, boundaryMatrixTopology] using hreg
let ρ := complementFlatHolonomy K A hA hAr hflat b
fun hinv => (groupCohomology.H0Iso (adjointRep ρ)).toLinearEquiv.symm
  ⟨toActual (σ b), hinv⟩
)
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actualH0FromSmoothScalar_value_rfl
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_AFTER_30_actualH0FromSmoothScalar_value_rfl\n"

end PQ_Contract_24


meta section
private def n6ccQ6DPostSourceCommandObserver (ownerName : Lean.Name) :
    Lean.Elab.Command.Linter where
  name := `n6ccQ6DPostSourceCommandObserver
  run := fun stx => do
    let currentOwner := (← Lean.getEnv).header.mainModule
    if currentOwner != ownerName then
      return
    let phase ← liftM <| IO.FS.readFile "temp/Task0608CCQ6D_COMMAND_LAST.txt"
    if phase != "N6CCQ6D_SOURCE_EOF_BEFORE_EXPECTED\n" then
      return
    let preview := String.ofList ((stx.reprint.getD "").toList.take 120)
    liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_POST_SOURCE_LAST.txt"
      (toString stx.getKind ++ "\n" ++ reprStr (stx.getPos?) ++ "\n" ++ preview ++ "\n")
run_cmd do
  let ownerName := (← Lean.getEnv).header.mainModule
  let phase ← liftM <| IO.FS.readFile "temp/Task0608CCQ6D_COMMAND_LAST.txt"
  let phaseByteCount : Nat := phase.toUTF8.size
  liftM <| Lean.Elab.Command.addLinter (n6ccQ6DPostSourceCommandObserver ownerName)
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_POST_SOURCE_REGISTRATION.txt"
    ("ownerName=" ++ toString ownerName ++ "\nphase_utf8_bytes=" ++
      toString phaseByteCount ++ "\nphase_begin\n" ++ phase ++ "phase_end\n")
end

run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6D_COMMAND_LAST.txt" "N6CCQ6D_SOURCE_EOF_BEFORE_EXPECTED\n"

end KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstruction
