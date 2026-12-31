import KnotHolonomy.ProofContracts20261013.AnalyticSmooth
import KnotHolonomy.ProofContracts20261013.AnalyticHodge
import KnotHolonomy.ProofContracts20261013.AnalyticIndex
import KnotHolonomy.ProofContracts20261013.AnalyticCylinderDomain
import KnotHolonomy.FrozenTasks20261013.Analytic
import KnotHolonomy.Handoff20261011.ActualTargetBirthCompactRepresentative

/-!
Typed dispatch contracts for the OPEN analytic work items.
`Contract` means an implication to prove, not an axiom or an available proof.
An accepted proof of Input -> Output remains conditional until all Input goals
have been discharged. True marks an empty list of unproved suppliers; existing
proved library results remain ordinary imports, never new assumptions.

Tasks 04.01--04.06 reuse their pinned existing declarations directly. Their
source-bound declarations and original proof receipts remain in CONTRACTS.json;
we do not require another worker to reprove those sources. The generic local
regularity package below deliberately quantifies over every K, nu, A and patch.
It is therefore strong enough to feed the existing generic correction consumer.
06.08 and 06.09 below cover the actual FIRST-ORDER fixed-nu_H part only. The
singular-ASD realization, selected nu_star and honest grading are NOT outputs.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.AnalyticTaskContracts
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open FlatCorrespondence SphereIntegration GaugeGeometry ManifoldConnections
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention BirthOriginalCompactPhysicalCore
open NativeDegreeZeroL2 BirthMeridionalDeRham
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm SpatialHessian
open FixedConeBridge FixedConeFamilyBridge EuclideanDirac
open KnotHolonomy.Analysis.SU2AngularConnection
open AnalyticOriginal AnalyticRegularity AnalyticSmooth AnalyticHodge
open AnalyticReference AnalyticTarget AnalyticRetainedPath AnalyticRetainedCylinder
open AnalyticIndex AnalyticCylinderDomain

/-- Exact CP003 supplier TYPE. Previously accepted source, current provider recovery
blocked by ActualTargetBirthPhysicalCore; this is not an axiom or supplied proof. -/
def BaselineWeakScalarMinimalSupplier : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (B : complementOriginalClosedOneForms (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2)
    (hB : HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B.val x))) ,
    let K := targetRepresentative m
    let hnu := targetConeIndex_pos m hm
    let A := (targetBaseline m hm).form
    let hA := (targetBaseline m hm).mem_su2
    let hreg := (targetBaseline m hm).smooth
    let T := minimalHessian K hnu z₀ A hA hreg
    let b := originalPhysicalCompactCore K (targetConeIndex m : ℝ) z₀ B.val hB
    let f := compactCoreToH K z₀ hnu b
    ∃ s : T.domain,
      nativeDegreeZeroH K (targetConeIndex m : ℝ) (s : H K (targetConeIndex m : ℝ)) = s ∧
      nativeDegreeZeroH K (targetConeIndex m : ℝ) (f - T s) = 0 ∧
      (∃ hr : f - T s ∈ T.domain, T ⟨f - T s, hr⟩ = 0) ∧
      ∃ hTs : T s ∈ T.domain,
        T ⟨T s, hTs⟩ = compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg b)

/-- Exact CP003 supplier TYPE. Previously accepted source, current provider recovery
blocked by ActualTargetBirthPhysicalCore; this is not an axiom or supplied proof. -/
def FullWeakScalarMinimalSupplier : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (B : complementOriginalClosedOneForms (targetRepresentative m)
      (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda))
    (hB : HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B.val x))) ,
    let K := targetRepresentative m
    let hnu := targetConeIndex_pos m hm
    let A := targetFullResidueForm m hm lambda
    let hA := targetFullResidueForm_mem_su2 m hm lambda
    let hreg := targetFullResidueForm_contMDiff m hm lambda
    let T := minimalHessian K hnu z₀ A hA hreg
    let b := originalPhysicalCompactCore K (targetConeIndex m : ℝ) z₀ B.val hB
    let f := compactCoreToH K z₀ hnu b
    ∃ s : T.domain,
      nativeDegreeZeroH K (targetConeIndex m : ℝ) (s : H K (targetConeIndex m : ℝ)) = s ∧
      nativeDegreeZeroH K (targetConeIndex m : ℝ) (f - T s) = 0 ∧
      (∃ hr : f - T s ∈ T.domain, T ⟨f - T s, hr⟩ = 0) ∧
      ∃ hTs : T s ∈ T.domain,
        T ⟨T s, hTs⟩ = compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg b)

/-- Exact CP003 supplier TYPE. Previously accepted source, current provider recovery
blocked by ActualTargetBirthPhysicalCore; this is not an axiom or supplied proof. -/
def MeridionalWeakScalarMinimalSupplier : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle)
    (B : complementOriginalClosedOneForms (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2)
    (hB : (complementOriginalExactOneForms (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth).mkQ B ∈
      originalNativeMeridionalDeRham (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)) ,
    let K := targetRepresentative m
    let hnu := targetConeIndex_pos m hm
    let A := (targetBaseline m hm).form
    let hA := (targetBaseline m hm).mem_su2
    let hreg := (targetBaseline m hm).smooth
    let T := minimalHessian K hnu z₀ A hA hreg
    ∃ B' : complementOriginalClosedOneForms K A hA,
      ∃ hcompact : HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B'.val x)),
        (complementOriginalExactOneForms K A hA hreg).mkQ B' =
          (complementOriginalExactOneForms K A hA hreg).mkQ B ∧
        let b := originalPhysicalCompactCore K (targetConeIndex m : ℝ) z₀ B'.val hcompact
        let f := compactCoreToH K z₀ hnu b
        f ∈ T.domain ∧
        ∃ s : T.domain,
          nativeDegreeZeroH K (targetConeIndex m : ℝ)
            (s : H K (targetConeIndex m : ℝ)) = s ∧
          nativeDegreeZeroH K (targetConeIndex m : ℝ) (f - T s) = 0 ∧
          (∃ hr : f - T s ∈ T.domain, T ⟨f - T s, hr⟩ = 0) ∧
          ∃ hTs : T s ∈ T.domain,
            T ⟨T s, hTs⟩ = compactCoreToH K z₀ hnu
              (compactCoreHessian K z₀ hnu A hA hreg b)

/-- No unproved upstream goal. Existing local H1 is an imported theorem. -/
def Task0501Input : Prop := True
abbrev Task0501Output : Prop :=
  KnotHolonomy.FrozenTasks20261013.Analytic.H2DerivativeBootstrap
def Task0501Contract : Prop := Task0501Input → Task0501Output

/-- Existing representation/quotient/compact-at-birth suppliers are already proved. -/
def Task0502Input : Prop := True
abbrev Task0502Output : Prop := FullMeridionalCompactRepresentative
def Task0502Contract : Prop := Task0502Input → Task0502Output

abbrev Task0503Input : Prop := Task0501Output
/-- Generic squared-output regularity with every original binder closed. -/
def NativeSquaredOutputH1Goal : Prop :=
  ∀ (K : Representative) (nu : ℝ) (hnu : 0 < nu) (z₀ : Circle)
    (R : ℝ) (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (chi eta : 𝓢(Spatial, ℝ)),
    SquaredLocalOutputH1 K hnu z₀ hR hRt A hA hreg p₀ chi eta

/-- Generic all-order squared-equation value AND output regularity. -/
def NativeSquaredAllOrdersGoal : Prop :=
  ∀ (K : Representative) (nu : ℝ) (hnu : 0 < nu) (z₀ : Circle)
    (R : ℝ) (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (chi eta : 𝓢(Spatial, ℝ)),
    SquaredLocalAllOrders K hnu z₀ hR hRt A hA hreg p₀ chi eta

/-- Generic kernel branch: separately consumable without squared-witness work. -/
def NativeKernelAllOrdersGoal : Prop :=
  ∀ (K : Representative) (nu : ℝ) (hnu : 0 < nu) (z₀ : Circle)
    (R : ℝ) (hR : 0 < R) (hRt : R ≤ tubeRadius K)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (p₀ : Complement K) (chi eta : 𝓢(Spatial, ℝ)),
    KernelLocalAllOrders K hnu z₀ hR hRt A hA hreg p₀ chi eta

/-- Each consumer below asks for only its required regularity component. -/
def Task0503Output : Prop :=
  NativeSquaredOutputH1Goal ∧ NativeSquaredAllOrdersGoal ∧ NativeKernelAllOrdersGoal
def Task0503Contract : Prop := Task0503Input → Task0503Output

/-- The same generic quantifiers as the correction output, supplied by 05.03. -/
abbrev Task0504Input : Prop := NativeSquaredAllOrdersGoal
def Task0504Output : Prop :=
  SmoothRepresentativeOfAllLocalOrders ∧ ExactCorrectionFromMinimalWitness
def Task0504Contract : Prop := Task0504Input → Task0504Output

/-- Only the same-class smooth component of 05.04 is needed for this branch.
It does not depend on 05.04's exact-correction component. -/
def Task0505Input : Prop :=
  NativeKernelAllOrdersGoal ∧ SmoothRepresentativeOfAllLocalOrders
def Task0505Output : Prop :=
  FullKernelMeridionalRepresentative ∧ FullExactKernelZero ∧
  FullScalarKernelH0Comparison ∧ ReferenceScalarKernelH0Comparison
def Task0505Contract : Prop := Task0505Input → Task0505Output

/-- Prior unfinished outputs; actual group-cohomology calculations are imports. -/
def Task0506Input : Prop :=
  Task0502Output ∧ FullWeakScalarMinimalSupplier ∧ NativeKernelAllOrdersGoal ∧
  Task0504Output ∧ Task0505Output
def Task0506Output : Prop :=
  FullOriginalHodge ∧ ReferenceOriginalHodge ∧
  BaselineKernelDimensionThree ∧ PositiveFullKernelDimensionZero ∧
  RetainedReferenceKernelDimensionOne
def Task0506Contract : Prop := Task0506Input → Task0506Output

/-- Existing same-domain and actual-family suppliers require no new premise. -/
def Task0602Input : Prop := True
abbrev Task0602Output : Prop := FullGraphContinuity
def Task0602Contract : Prop := Task0602Input → Task0602Output

/-- Request only the dimension component of 05.06, not its unused Hodge maps. -/
def Task0604Input : Prop :=
  PositiveFullKernelDimensionZero ∧ RetainedReferenceKernelDimensionOne ∧ Task0602Output
def Task0604Output : Prop := FullUniformGap ∧ RetainedReferenceUniformGap
def Task0604Contract : Prop := Task0604Input → Task0604Output

abbrev Task0605Input : Prop := Task0602Output
def Task0605Output : Prop :=
  FullRetainedCoefficientBound ∧ RetainedPathCommonDomain ∧
  RetainedPathContinuityAndContraction
def Task0605Contract : Prop := Task0605Input → Task0605Output

abbrev Task0606Input : Prop := Task0605Output
def Task0606Output : Prop :=
  WeightedClosedRealization ∧ WeightedAdjointIdentification ∧
  FirstCylinderClosedJet ∧ WeightedFirstDomainIdentification
def Task0606Contract : Prop := Task0606Input → Task0606Output

/-- Fixed-nu_H first-order portion only. Higher order/ASD comparison is 09.01. -/
def Task0608Input : Prop :=
  Task0604Output ∧ RetainedPathContinuityAndContraction ∧ Task0606Output
def Task0608FirstOrderOutput : Prop :=
  PointwiseSmallWeightFredholm ∧ UniformChamberFredholmIndex
def Task0608FirstOrderContract : Prop := Task0608Input → Task0608FirstOrderOutput

/-- No honest-grade premise is used: that would create a dependency cycle. -/
def Task0609Input : Prop :=
  BaselineKernelDimensionThree ∧ PositiveFullKernelDimensionZero ∧
  RetainedReferenceKernelDimensionOne ∧ Task0605Output ∧ Task0608FirstOrderOutput
abbrev Task0609FirstOrderOutput : Prop := ActualFirstOrderIndexBound
def Task0609FirstOrderContract : Prop := Task0609Input → Task0609FirstOrderOutput

end KnotHolonomy.ProofContracts20261013.AnalyticTaskContracts
