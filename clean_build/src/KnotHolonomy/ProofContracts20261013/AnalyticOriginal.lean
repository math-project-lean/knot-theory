import KnotHolonomy.Handoff20261011.ActualTargetFullDomain
import KnotHolonomy.Handoff20261011.ActualTargetBirthMeridional
import KnotHolonomy.Handoff20261011.BirthMeridionalDeRham
import KnotHolonomy.Handoff20261011.BirthOriginalPhysicalExactCorrection
import KnotHolonomy.Handoff20261011.NativeDegreeZeroL2

/-! Original closed/exact quotient contracts and physical same-class identities.
Only propositions and transparent carrier abbreviations are declared here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.AnalyticOriginal
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention BirthMeridionalDeRham
open BirthOriginalCompactPhysicalCore BirthOriginalPhysicalExactCorrection NativeDegreeZeroL2
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open FlatCorrespondence GaugeGeometry ManifoldConnections SphereIntegration
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- 05.02: every input and output uses the same original full-family quotient. -/
def FullMeridionalCompactRepresentative : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (lambda : birthTargetResidueInterval m),
    let K := targetRepresentative m
    let A := targetFullResidueForm m hm lambda
    let hA := targetFullResidueForm_mem_su2 m hm lambda
    let hreg := targetFullResidueForm_contMDiff m hm lambda
    let hflat := targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda)
    ∀ B : complementOriginalClosedOneForms K A hA,
      (complementOriginalExactOneForms K A hA hreg).mkQ B ∈
        originalNativeMeridionalDeRham K A hA hreg hflat
          (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m) →
      ∃ B' : complementOriginalClosedOneForms K A hA,
        HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B'.val x)) ∧
        (complementOriginalExactOneForms K A hA hreg).mkQ B' =
          (complementOriginalExactOneForms K A hA hreg).mkQ B

/-- The same smooth native representative, not an arbitrary representative type. -/
def HasSmoothNativeRepresentative (K : Representative) (nu : ℝ) (z₀ : Circle)
    (u : H K nu) : Prop :=
  ∃ U : SmoothExtended K,
    ∃ hU : NativeMemL2 K nu z₀ (smoothNativeField K U),
      toH K nu z₀ (smoothNativeField K U) hU = u

/-- 05.04 actual witness consumer, generic in the original connection so the
same goal specializes to the baseline and to every selected full parameter.
All input domain/equation facts are outputs of 04.06, not new final assumptions.
The negative scalar class fixes the original correction sign and the witness. -/
def ExactCorrectionFromMinimalWitness : Prop :=
  ∀ (K : Representative) (nu : ℝ) (hnu : 0 < nu) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ p, complementCurvature K A p = 0)
    (B : complementOriginalClosedOneForms K A hA)
    (hB : HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B.val x))),
    let T := minimalHessian K hnu z₀ A hA hreg
    let b := originalPhysicalCompactCore K nu z₀ B.val hB
    let f := compactCoreToH K z₀ hnu b
    ∀ (s : T.domain),
      nativeDegreeZeroH K nu (s : H K nu) = s →
      (∃ hr : f - T s ∈ T.domain, T ⟨f - T s, hr⟩ = 0) →
      ∀ hTs : T s ∈ T.domain,
        T ⟨T s, hTs⟩ = compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg b) →
      ∃ σ : ConeSmoothSection K su2,
        ∃ hσ : NativeMemL2 K nu z₀
          (smoothNativeField K (originalPhysicalGauge K σ, 0)),
        ∃ hcorr : NativeMemL2 K nu z₀
          (smoothNativeField K (originalPhysicalExtended K
            (originalExactCorrection K A hA hreg hflat B σ).val)),
          toH K nu z₀ (smoothNativeField K (originalPhysicalGauge K σ, 0)) hσ =
            -(s : H K nu) ∧
          toH K nu z₀ (smoothNativeField K (originalPhysicalExtended K
            (originalExactCorrection K A hA hreg hflat B σ).val)) hcorr = f - T s ∧
          nativeConeExtendedHessian K hnu.ne' z₀ A hA hreg
            (originalPhysicalExtended K (originalExactCorrection K A hA hreg hflat B σ).val) = 0 ∧
          (complementOriginalExactOneForms K A hA hreg).mkQ
              (originalExactCorrection K A hA hreg hflat B σ) =
            (complementOriginalExactOneForms K A hA hreg).mkQ B

/-- 05.05 meridional boundary output for every actual degree-one kernel value.
The original smooth representative, its finite L2 realization and same class
are outputs; no boundary condition is inserted as an input. -/
def FullKernelMeridionalRepresentative : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m),
    let K := targetRepresentative m
    let nu : ℝ := targetConeIndex m
    let A := targetFullResidueForm m hm lambda
    let hA := targetFullResidueForm_mem_su2 m hm lambda
    let hreg := targetFullResidueForm_contMDiff m hm lambda
    let hflat := targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda)
    let T := targetFullMinimalHessian m hm z₀ lambda
    ∀ u : T.domain, T u = 0 → nativeDegreeZeroH K nu (u : H K nu) = 0 →
      ∃ B : complementOriginalClosedOneForms K A hA,
        ∃ hB : NativeMemL2 K nu z₀ (smoothNativeField K (originalPhysicalExtended K B.val)),
          toH K nu z₀ (smoothNativeField K (originalPhysicalExtended K B.val)) hB = u ∧
          (complementOriginalExactOneForms K A hA hreg).mkQ B ∈
            originalNativeMeridionalDeRham K A hA hreg hflat
              (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)

/-- 05.05 injectivity: the exact potential is ANY original smooth potential.
Its L2 norm, compact support and membership in an operator domain are not inputs. -/
def FullExactKernelZero : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (z₀ : Circle) (lambda : birthTargetResidueInterval m),
    let K := targetRepresentative m
    let nu : ℝ := targetConeIndex m
    let A := targetFullResidueForm m hm lambda
    let hA := targetFullResidueForm_mem_su2 m hm lambda
    let hreg := targetFullResidueForm_contMDiff m hm lambda
    let T := targetFullMinimalHessian m hm z₀ lambda
    ∀ (B : complementOriginalClosedOneForms K A hA)
      (hB : NativeMemL2 K nu z₀ (smoothNativeField K (originalPhysicalExtended K B.val))),
      let u := toH K nu z₀ (smoothNativeField K (originalPhysicalExtended K B.val)) hB
      ∀ hu : u ∈ T.domain, T ⟨u, hu⟩ = 0 →
        (complementOriginalExactOneForms K A hA hreg).mkQ B = 0 → u = 0

end KnotHolonomy.ProofContracts20261013.AnalyticOriginal
