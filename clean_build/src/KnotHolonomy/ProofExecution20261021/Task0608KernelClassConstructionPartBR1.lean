import KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionPartAR1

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

section PQ_Contract_8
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
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_BEFORE_14_actual_local_rigidity\n"

#n6cc_no_info in
theorem actual_local_rigidity :
letI : AddCommGroup Matrix2 := boundaryMatrixAddCommGroup
letI : Module ℝ Matrix2 := boundaryMatrixModule
letI : TopologicalSpace Matrix2 := boundaryMatrixTopology
letI : ChartedSpace Matrix2 Matrix2 := _root_.chartedSpaceSelf Matrix2
letI : LieRing Matrix2 := LieRing.ofAssociativeRing
letI : Module ℝ su2 := nativeSU2Module
letI := @coreFiber_topologicalAddGroup
letI := @coreFiber_continuousSMul
∀ (center : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3) (r : ℝ) (f : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2),
  0 < r →
  let μr : Measure _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 := volume.restrict (Metric.ball center r)
  let e : Fin 3 → _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 := fun i =>
    (EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin 3)) i
  AEStronglyMeasurable f μr →
  Integrable (fun x => ‖f x‖ ^ 2) μr →
  (∀ (i : Fin 3) (φ : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeR3 → ℝ) (v : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2),
    ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) φ → HasCompactSupport φ →
    tsupport φ ⊆ Metric.ball center r →
    (∫ x, inner ℝ (f x) v * (fderiv ℝ φ x (e i)) ∂μr) = 0) →
  ∃ w : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.NativeHSU2, f =ᵐ[μr] (fun _ => w)
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actual_local_rigidity
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_AFTER_14_actual_local_rigidity\n"

end PQ_Contract_8

section PQ_Contract_9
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
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_BEFORE_15_actual_weakFamily_total\n"

#n6cc_no_info in
theorem actual_weakFamily_total :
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
∀ (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq),
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.nativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq (toH K nu z0 Nq hNq) →
 Nonempty (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq)
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actual_weakFamily_total
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_AFTER_15_actual_weakFamily_total\n"

end PQ_Contract_9

section PQ_Contract_10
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
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_BEFORE_16_actual_weakFamily_class_unique\n"

#n6cc_no_info in
theorem actual_weakFamily_class_unique :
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
∀ (N1 N2 : NativeField K)
 (hN1 : NativeMemL2 K nu z0 N1) (hN2 : NativeMemL2 K nu z0 N2)
 (F1 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N1) (F2 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N2),
 toH K nu z0 N1 hN1 = toH K nu z0 N2 hN2 →
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N1 F1 = _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N2 F2
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actual_weakFamily_class_unique
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_AFTER_16_actual_weakFamily_class_unique\n"

end PQ_Contract_10

section PQ_Contract_11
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
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_BEFORE_17_actual_weakFamily_class_linear\n"

#n6cc_no_info in
theorem actual_weakFamily_class_linear :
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
∀ (N1 N2 N3 : NativeField K)
 (hN1 : NativeMemL2 K nu z0 N1) (hN2 : NativeMemL2 K nu z0 N2) (hN3 : NativeMemL2 K nu z0 N3)
 (F1 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N1) (F2 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N2) (F3 : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe N3) (a0 b0 : ℝ),
 toH K nu z0 N3 hN3 = a0 • toH K nu z0 N1 hN1 + b0 • toH K nu z0 N2 hN2 →
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N3 F3 = a0 • _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N1 F1 + b0 • _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe N2 F2
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actual_weakFamily_class_linear
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_AFTER_17_actual_weakFamily_class_linear\n"

end PQ_Contract_11

section PQ_Contract_12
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
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_BEFORE_18_actual_weakFamily_realizes\n"

#n6cc_no_info in
theorem actual_weakFamily_realizes :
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
∀ (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq) (u : H K nu),
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.nativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u →
 ∀ F : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq,
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe u
  (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq F)
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actual_weakFamily_realizes
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_AFTER_18_actual_weakFamily_realizes\n"

end PQ_Contract_12

section PQ_Contract_13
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
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_BEFORE_19_actual_normalized_weakFamily_total\n"

#n6cc_no_info in
theorem actual_normalized_weakFamily_total :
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
∀ (u : H K nu) (Nq : NativeField K) (hNq : NativeMemL2 K nu z0 Nq),
 _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.nativeWitness K nu z0 A hA hreg hflat b Rgeom S Nq hNq u →
 ∃ F : _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.WeakFamily K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq,
  (∀ i : S,
   _root_.KnotHolonomy.ProofExecution20261021.Task0608LocalWeakPrimitive.ballMean
    (Rgeom i.val / 2) (F.1 i) = 0) ∧
  _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe u
   (_root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.familyClass K nu z0 A hA hreg hflat b Rgeom S D Bframe Nq F)
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actual_normalized_weakFamily_total
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_AFTER_19_actual_normalized_weakFamily_total\n"

end PQ_Contract_13

section PQ_Contract_15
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
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_BEFORE_21_actual_graph_weak_correction_preserves_original_class\n"

#n6cc_no_info in
theorem actual_graph_weak_correction_preserves_original_class :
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
    (hreg : _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity K A)
    (hflat : ∀ p, complementCurvature K A p = 0) (b : Complement K),
  let hAr : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2) := by
    simpa only [_root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.kphiNativeCanonicalRegularity,
      boundaryMatrixAddCommGroup, boundaryMatrixModule, boundaryMatrixTopology] using hreg
  letI : LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K
  let T := _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.minimalHessian K hnu z0 A hA hreg
  ∀ (Rgeom : Complement K → ℝ) (S : Set (Complement K))
    (D : SimplyConnectedOpenCover (Complement K) S) (Bframe : S → SU2),
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedGeometry K z0 Rgeom S D →
    _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.fixedFrames K A hA hreg hflat b S D Bframe →
    ∀ L : T.ker →ₗ[ℝ]
      _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr,
      (
        (∀ u : T.ker,
          _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) (L u)) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes true K nu z0 A hA hreg hflat b Rgeom S D Bframe
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) c → c = L u) ∧
        (∀ (u : T.ker)
          (c : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalNativeDeRhamH1 K A hA hAr),
          _root_.KnotHolonomy.ProofExecution20261021.Task0608KernelClasses.realizes false K nu z0 A hA hreg hflat b Rgeom S D Bframe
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
      ) →
    ∀ (u : T.ker)
      (B : _root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalClosedOneForms K A hA),
      let NB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K := fun p =>
        (0, _root_.KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.toActual.symm.toContinuousLinearMap.comp (B.val p))
      ∀ (hNB : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 NB)
        (xi : Complement K → _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalKernelNativeInput.NativeWL1HSU2),
        let Nxi : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeField K := fun p => (xi p, 0)
        ∀ hNxi : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.NativeMemL2 K nu z0 Nxi,
          (_root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 Nxi hNxi,
            (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) -
              _root_.KnotHolonomy.ProofExecution20261021.Task0608OriginalScalarProjection.scalarProjectionH K nu (u : _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.H K nu) -
              _root_.KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone.toH K nu z0 NB hNB) ∈ T.graph →
          L u = (_root_.KnotHolonomy.Dots.Development.FlatCorrespondence.complementOriginalExactOneForms K A hA hAr).mkQ B
 := @KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstructionImplementation.actual_graph_weak_correction_preserves_original_class
run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_AFTER_21_actual_graph_weak_correction_preserves_original_class\n"

end PQ_Contract_15


meta section
private def n6ccQ6BPostSourceCommandObserver (ownerName : Lean.Name) :
    Lean.Elab.Command.Linter where
  name := `n6ccQ6BPostSourceCommandObserver
  run := fun stx => do
    let currentOwner := (← Lean.getEnv).header.mainModule
    if currentOwner != ownerName then
      return
    let phase ← liftM <| IO.FS.readFile "temp/Task0608CCQ6B_COMMAND_LAST.txt"
    if phase != "N6CCQ6B_SOURCE_EOF_BEFORE_EXPECTED\n" then
      return
    let preview := String.ofList ((stx.reprint.getD "").toList.take 120)
    liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_POST_SOURCE_LAST.txt"
      (toString stx.getKind ++ "\n" ++ reprStr (stx.getPos?) ++ "\n" ++ preview ++ "\n")
run_cmd do
  let ownerName := (← Lean.getEnv).header.mainModule
  let phase ← liftM <| IO.FS.readFile "temp/Task0608CCQ6B_COMMAND_LAST.txt"
  let phaseByteCount : Nat := phase.toUTF8.size
  liftM <| Lean.Elab.Command.addLinter (n6ccQ6BPostSourceCommandObserver ownerName)
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_POST_SOURCE_REGISTRATION.txt"
    ("ownerName=" ++ toString ownerName ++ "\nphase_utf8_bytes=" ++
      toString phaseByteCount ++ "\nphase_begin\n" ++ phase ++ "phase_end\n")
end

run_cmd do
  liftM <| IO.FS.writeFile "temp/Task0608CCQ6B_COMMAND_LAST.txt" "N6CCQ6B_SOURCE_EOF_BEFORE_EXPECTED\n"

end KnotHolonomy.ProofExecution20261021.Task0608KernelClassConstruction
