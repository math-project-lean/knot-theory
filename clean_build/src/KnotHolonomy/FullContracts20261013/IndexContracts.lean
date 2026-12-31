import KnotHolonomy.FullContracts20261013.AnalyticDomains
import KnotHolonomy.ProofContracts20261013.AnalyticTaskContracts
import KnotHolonomy.FullContracts20261013.HonestLift
import KnotHolonomy.ProofContracts20261013.AnalyticReference
import KnotHolonomy.ProofContracts20261013.AnalyticHodge
import KnotHolonomy.ContractIntegration20261013.IndexCoefficient

/-! Same-cone spatial and index contracts. The final common-cone existential
will use the concrete ASD/Sobolev definitions; no numerical threshold is an
assumed substitute for analytic admissibility. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.FullContracts20261013.IndexContracts
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013
open ConeSpatial ConeCylinder AnalyticPath AnalyticRetainedPath AnalyticRetainedCylinder
open KnotHolonomy.FullContracts20261013.AnalyticDomains
open FlatCorrespondence RepresentationDeformation
open BirthOriginalCompactPhysicalCore BirthMeridionalDeRham
open AnalyticHodge AnalyticReference
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module


/-- Kernel multiplicities of the actual same-cone original operators, including
finiteness. The retained reference has dimension one only strictly after birth. -/
def EndpointKernelDataAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ z₀ : Circle,
    FiniteDimensional ℝ (BaselineAt m hm nu hnu z₀).toFun.ker ∧
    Module.finrank ℝ (BaselineAt m hm nu hnu z₀).toFun.ker = 3 ∧
    ∀ lambda : birthTargetResidueInterval m, birthTargetLowerResidue m < lambda.val →
      FiniteDimensional ℝ (MinimalAt m hm nu hnu z₀ lambda).toFun.ker ∧
      Module.finrank ℝ (MinimalAt m hm nu hnu z₀ lambda).toFun.ker = 0 ∧
      FiniteDimensional ℝ (ReferenceAt m hm nu hnu z₀ lambda).toFun.ker ∧
      Module.finrank ℝ (ReferenceAt m hm nu hnu z₀ lambda).toFun.ker = 1

/-- Unshifted gap away from the actual kernel on each of the two endpoints. -/
def TwoEndpointGapAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (lambda₁ : birthTargetResidueInterval m),
    birthTargetLowerResidue m < lambda₁.val →
      ∃ delta : ℝ, 0 < delta ∧ ∀ lambda : birthTargetResidueInterval m,
        lambda₁.val ≤ lambda.val →
          (∀ u : (MinimalAt m hm nu hnu z₀ lambda).domain,
            (∀ v : (MinimalAt m hm nu hnu z₀ lambda).domain,
              MinimalAt m hm nu hnu z₀ lambda v = 0 →
                ⟪(u : HilbertAt m nu),(v : HilbertAt m nu)⟫_ℝ = 0) →
            delta * ‖(u : HilbertAt m nu)‖ ≤ ‖MinimalAt m hm nu hnu z₀ lambda u‖) ∧
          (∀ u : (ReferenceAt m hm nu hnu z₀ lambda).domain,
            (∀ v : (ReferenceAt m hm nu hnu z₀ lambda).domain,
              ReferenceAt m hm nu hnu z₀ lambda v = 0 →
                ⟪(u : HilbertAt m nu),(v : HilbertAt m nu)⟫_ℝ = 0) →
            delta * ‖(u : HilbertAt m nu)‖ ≤ ‖ReferenceAt m hm nu hnu z₀ lambda u‖)

/-- Genuine compact graph inclusion, adjoint identities and common domain.
Continuity has separate owners and is not duplicated in this supplier. -/
def SpatialClosureAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ z₀ : Circle,
    MinMaxGoalAt m hm nu hnu z₀ ∧ CommonDomainGoalAt m hm nu hnu z₀ ∧
    (BaselineAt m hm nu hnu z₀).adjoint = BaselineAt m hm nu hnu z₀ ∧
    IsCompactOperator (nativeGraphValue (targetRepresentative m) hnu z₀
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth) ∧
    (∀ lambda : birthTargetResidueInterval m,
      (MinimalAt m hm nu hnu z₀ lambda).domain = (BaselineAt m hm nu hnu z₀).domain ∧
      (ReferenceAt m hm nu hnu z₀ lambda).domain = (BaselineAt m hm nu hnu z₀).domain ∧
      (MinimalAt m hm nu hnu z₀ lambda).adjoint = MinimalAt m hm nu hnu z₀ lambda ∧
      (ReferenceAt m hm nu hnu z₀ lambda).adjoint = ReferenceAt m hm nu hnu z₀ lambda)

/-- Both actual endpoint families in the SAME graph norm. This is assembled
from full-family 06.02 and retained-reference 06.04 continuity outputs. -/
def SpatialGraphContinuityAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ z₀ : Circle,
    ∃ F R : birthTargetResidueInterval m → (BaselineGraphAt m hm nu hnu z₀ →L[ℝ] HilbertAt m nu),
      Continuous F ∧ Continuous R ∧
      ∀ (lambda : birthTargetResidueInterval m) (u : BaselineGraphAt m hm nu hnu z₀),
        (nativeGraphValue (targetRepresentative m) hnu z₀
          (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth u,
          F lambda u) ∈ (MinimalAt m hm nu hnu z₀ lambda).graph ∧
        (nativeGraphValue (targetRepresentative m) hnu z₀
          (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth u,
          R lambda u) ∈ (ReferenceAt m hm nu hnu z₀ lambda).graph

/-- Combined applicability keeps the two separately owned outputs explicit. -/
def SpatialAnalyticDataAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  SpatialClosureAt m hm nu hnu ∧ SpatialGraphContinuityAt m hm nu hnu

/-- The exact retained path common domain and graph-norm continuity/contraction.
This does not change the flat retained R_lambda into a radial reference. -/
def RetainedPathAnalyticAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (chi : ℝ → ℝ), CutoffConditions chi →
    (∀ (lambda : birthTargetResidueInterval m) (t : ℝ),
      (RetainedCutoffMinimalAt m hm nu hnu z₀ lambda chi t).domain =
        (BaselineAt m hm nu hnu z₀).domain) ∧
    ∃ F : birthTargetResidueInterval m → ℝ → (BaselineGraphAt m hm nu hnu z₀ →L[ℝ] HilbertAt m nu),
      (∀ (lambda : birthTargetResidueInterval m) (t : ℝ) (u : BaselineGraphAt m hm nu hnu z₀),
        (nativeGraphValue (targetRepresentative m) hnu z₀
          (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth u,
          F lambda t u) ∈ (RetainedCutoffMinimalAt m hm nu hnu z₀ lambda chi t).graph) ∧
      (∀ lambda, ContDiff ℝ 1 (F lambda)) ∧
      (∀ (lambda₀ : birthTargetResidueInterval m) (eta : ℝ), 0 < eta →
        ∃ delta : ℝ, 0 < delta ∧ ∀ lambda : birthTargetResidueInterval m,
          |lambda.val - lambda₀.val| < delta → ∀ t : ℝ, ‖F lambda t - F lambda₀ t‖ < eta) ∧
      (∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
        ∀ lambda : birthTargetResidueInterval m,
          |lambda.val - birthTargetLowerResidue m| < delta → ∀ t : ℝ,
            ‖F lambda t - nativeGraphOutput (targetRepresentative m) hnu z₀
              (targetBaseline m hm).form (targetBaseline m hm).mem_su2
              (targetBaseline m hm).smooth‖ < eta)

/-- Full first-order analytic applicability; each conjunct is a target to prove.
The numerical cone inequalities alone do not imply this by definition. -/
def FirstOrderAdmissibilityAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  SpatialAnalyticDataAt m hm nu hnu ∧ EndpointKernelDataAt m hm nu hnu ∧
  TwoEndpointGapAt m hm nu hnu ∧ RetainedPathAnalyticAt m hm nu hnu ∧
  FredholmTransportAt m hm nu hnu

/-- 06.08 full R3-prime estimates and actual fixed-domain index transport. -/
abbrev Task0608OutputAt := FredholmTransportAt

/-- Negative inertia inside the actual finite spectral cluster of the endpoint.
The shift is +epsilon for the full left end and -epsilon for the retained right.
This definition never counts the infinite negative spectrum outside the block. -/
def NegativeSmallSpectralSpace (m nu : ℕ)
    (T : LinearPMap (RingHom.id ℝ) (HilbertAt m nu) (HilbertAt m nu))
    (radius shift : ℝ) : Submodule ℝ (HilbertAt m nu) :=
  Submodule.span ℝ {u | ∃ eigenvalue : ℝ, |eigenvalue| < radius ∧
    eigenvalue + shift < 0 ∧ ∃ hu : u ∈ T.domain, T ⟨u,hu⟩ = eigenvalue • u}

/-- Exact finite-block matching formula near birth. The small positive weight
is chosen after the strict target residue, avoiding a false uniform gap as the
nonzero eigenvalues approach zero at birth. -/
def NearBirthInertiaFormulaAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (chi h : ℝ → ℝ), CutoffConditions chi → WeightProfile h →
    ∃ radius delta : ℝ, 0 < radius ∧ 0 < delta ∧
      ∀ lambda : birthTargetResidueInterval m,
        birthTargetLowerResidue m < lambda.val →
        lambda.val - birthTargetLowerResidue m < delta →
          ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ epsilon₀ < radius ∧ ∀ epsilon : ℝ,
            0 < epsilon → epsilon < epsilon₀ →
              FiniteDimensional ℝ
                (NegativeSmallSpectralSpace m nu (MinimalAt m hm nu hnu z₀ lambda) radius epsilon) ∧
              FiniteDimensional ℝ
                (NegativeSmallSpectralSpace m nu (ReferenceAt m hm nu hnu z₀ lambda) radius (-epsilon)) ∧
              ∃ P : LinearPMap (RingHom.id ℝ) (TargetYAt m nu) (TargetYAt m nu),
                RealizesWeightedFredholmAt m hm nu hnu z₀ lambda chi h epsilon P ∧
                PartialMapIndexAt m nu P =
                  (Module.finrank ℝ
                    (NegativeSmallSpectralSpace m nu (MinimalAt m hm nu hnu z₀ lambda) radius epsilon) : ℤ) -
                  (Module.finrank ℝ
                    (NegativeSmallSpectralSpace m nu (ReferenceAt m hm nu hnu z₀ lambda) radius (-epsilon)) : ℤ)

/-- 06.09's literal finite block and numerical operator-index conclusion. The
same-lift absolute-grade output is joined after the genuine lift/domain API. -/
def Task0609AnalyticOutputAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  FiniteBirthBlockAt m hm nu hnu ∧ NearBirthInertiaFormulaAt m hm nu hnu ∧
    FirstOrderOutputAt m hm nu hnu

/-- A finite actual time/spatial jet grid. Entries outside total order k vanish. -/
abbrev MixedJetGrid (m nu k : ℕ) := Fin (k+1) → Fin (k+1) → TargetYAt m nu

/-- Literal mixed weak derivatives for the unchanged retained reference Hessian at this target. -/
def MixedJetSetAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) (k : ℕ) : Set (MixedJetGrid m nu k) :=
  {J | (∀ i j : Fin (k+1), k < i.val + j.val → J i j = 0) ∧
    (∀ (i : Fin k) (j : Fin (k+1)), i.val + j.val < k →
      TimeWeakDerivativeAt m nu (J i.castSucc j) (J i.succ j)) ∧
    (∀ (i : Fin (k+1)) (j : Fin k), i.val + j.val < k →
      ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
        ((J i j.castSucc) t, (J i j.succ) t) ∈ (ReferenceAt m hm nu hnu z₀ lambda).graph)}

/-- Canonical graph completion in the finite product of the actual L2 spaces.
Identifying this completion with the literal weak-derivative set is an output. -/
def MixedSobolevAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) (k : ℕ) : ClosedSubmodule ℝ (MixedJetGrid m nu k) :=
  Submodule.closure (Submodule.span ℝ (MixedJetSetAt m hm nu hnu z₀ lambda k))

def mixedSobolevValue (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) (k : ℕ) (u : MixedSobolevAt m hm nu hnu z₀ lambda k) : TargetYAt m nu :=
  (u : MixedJetGrid m nu k) 0 0

/-- Closedness and no extra completion values, plus faithfulness of zeroth jet. -/
def MixedSobolevIdentificationAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ)
    (hnu : 0 < (nu : ℝ)) (z₀ : Circle) (lambda : birthTargetResidueInterval m) (k : ℕ) : Prop :=
  (MixedSobolevAt m hm nu hnu z₀ lambda k : Set (MixedJetGrid m nu k)) =
      MixedJetSetAt m hm nu hnu z₀ lambda k ∧
    Function.Injective (mixedSobolevValue m hm nu hnu z₀ lambda k)

/-- The target-reference first-jet norm is compared with the original fixed
birth first domain by an actual value-preserving bounded linear equivalence.
Only the first domain is transported this way; no birth higher-power equality
is assumed at an irrational birth residue. -/
def ReferenceFirstJetEquivalenceAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ)
    (hnu : 0 < (nu : ℝ)) (z₀ : Circle) (lambda : birthTargetResidueInterval m) : Prop :=
  ∃ e : FirstJetSpaceAt m hm nu hnu z₀ ≃L[ℝ]
    MixedSobolevAt m hm nu hnu z₀ lambda 1,
    ∀ u : FirstJetSpaceAt m hm nu hnu z₀,
      mixedSobolevValue m hm nu hnu z₀ lambda 1 (e u) =
        (u : TargetYAt m nu × TargetYAt m nu × TargetYAt m nu).1

/-- The higher graph is the exact restriction of the SAME weighted equation,
not an independently named differential operator or an arbitrary Banach map. -/
def HighOrderGraphAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) (chi h : ℝ → ℝ)
    (epsilon : ℝ) (k : ℕ) :
    Set (MixedSobolevAt m hm nu hnu z₀ lambda k × MixedSobolevAt m hm nu hnu z₀ lambda (k-1)) :=
  {uf | (mixedSobolevValue m hm nu hnu z₀ lambda k uf.1,
    mixedSobolevValue m hm nu hnu z₀ lambda (k-1) uf.2) ∈
      WeightedCylinderGraphAt m hm nu hnu z₀ lambda chi epsilon h}

/-- Higher-order Sobolev comparisons use the original manuscript's smooth
cutoff, not the broader C1 cutoff class sufficient for first-order analysis. -/
def SmoothCutoffConditions (chi : ℝ → ℝ) : Prop :=
  CutoffConditions chi ∧ ContDiff ℝ ∞ chi

/-- The original positive-decay representative. This is a function, not an
assertion that every inverse-weight representative lies in the unweighted L2. -/
def originalDecayRepresentative (m nu : ℕ) (epsilon : ℝ) (h : ℝ → ℝ)
    (u : TargetYAt m nu) : ℝ → HilbertAt m nu :=
  fun t => Real.exp (-epsilon * h t) • u t

/-- Original cokernel representatives have the DUAL weight: z=exp(w)*v.
They are deliberately not forced into the original decaying domain. -/
def originalAdjointRepresentative (m nu : ℕ) (epsilon : ℝ) (h : ℝ → ℝ)
    (v : TargetYAt m nu) : ℝ → HilbertAt m nu :=
  fun t => Real.exp (epsilon * h t) • v t

/-- The exact pairing and inverse-weight equalities used in the ASD comparison. -/
def DualWeightConventionAt (m nu : ℕ) (epsilon : ℝ) (h : ℝ → ℝ) : Prop :=
  (∀ (v : TargetYAt m nu) (t : ℝ),
    Real.exp (-epsilon * h t) • originalAdjointRepresentative m nu epsilon h v t = v t) ∧
  ∀ (u v : TargetYAt m nu) (t : ℝ),
    ⟪originalDecayRepresentative m nu epsilon h u t,
      originalAdjointRepresentative m nu epsilon h v t⟫_ℝ = ⟪u t,v t⟫_ℝ

/-- At the prescribed rational target only, construct the higher-order bounded
Fredholm map and prove kernel/range/cokernel representative comparison with the
ordinary L2-adjoint first-order realization. The geometric covariant Sobolev
comparison is a separate explicit output; graph powers are not renamed as it. -/
def GraphOrderComparisonAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (omega : ℚ) (homega : (omega : ℝ) ∈ birthTargetResidueInterval m) (k : ℕ) : Prop :=
  let lambda : birthTargetResidueInterval m := ⟨(omega : ℝ),homega⟩
  ∀ (z₀ : Circle) (chi h : ℝ → ℝ), SmoothCutoffConditions chi → WeightProfile h →
    ReferenceFirstJetEquivalenceAt m hm nu hnu z₀ lambda ∧
    MixedSobolevIdentificationAt m hm nu hnu z₀ lambda k ∧
    MixedSobolevIdentificationAt m hm nu hnu z₀ lambda (k-1) ∧
    ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ epsilon : ℝ,
      0 < epsilon → epsilon < epsilon₀ →
        ∃ P : LinearPMap (RingHom.id ℝ) (TargetYAt m nu) (TargetYAt m nu),
          RealizesWeightedFredholmAt m hm nu hnu z₀ lambda chi h epsilon P ∧
          ∃ Q : MixedSobolevAt m hm nu hnu z₀ lambda k →L[ℝ]
            MixedSobolevAt m hm nu hnu z₀ lambda (k-1),
            Q.IsFredholm ∧
            (∀ u f, Q u = f ↔ (u,f) ∈ HighOrderGraphAt m hm nu hnu z₀ lambda chi h epsilon k) ∧
            Q.index = PartialMapIndexAt m nu P ∧
            (∀ v : P.toFun.ker, ∃ u : Q.ker,
              mixedSobolevValue m hm nu hnu z₀ lambda k (u : MixedSobolevAt m hm nu hnu z₀ lambda k) =
                ((v : P.domain) : TargetYAt m nu)) ∧
            (∀ f : MixedSobolevAt m hm nu hnu z₀ lambda (k-1),
              f ∈ LinearMap.range Q.toLinearMap ↔
                mixedSobolevValue m hm nu hnu z₀ lambda (k-1) f ∈ Set.range P) ∧
            (∀ v : P.adjoint.toFun.ker, ∃ u : MixedSobolevAt m hm nu hnu z₀ lambda k,
              mixedSobolevValue m hm nu hnu z₀ lambda k u =
                ((v : P.adjoint.domain) : TargetYAt m nu))

/-- The analytic part of the common-cone existence theorem. The SAME integer
serves every residue in the first-order homotopy and the prescribed rational
higher-order endpoint. All applicability properties are conclusions. -/
def Task0601AnalyticExistence : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℚ) (k : ℕ),
    3 ≤ k → birthTargetLowerResidue m < (omega : ℝ) →
    (omega : ℝ) ≤ birthTargetUpperResidue m →
      ∃ (nu : ℕ) (hnu : 0 < (nu : ℝ)),
        KnownConeConstraints m omega k nu ∧ FirstOrderAdmissibilityAt m hm nu hnu ∧
        ∀ homega : (omega : ℝ) ∈ birthTargetResidueInterval m,
          GraphOrderComparisonAt m hm nu hnu omega homega k

/-- Eventual validity for ALL sufficiently large compatible integers.
Merely unbounded/cofinal sets cannot be intersected to select a common cone. -/
def EventuallyCompatibleCone (omega : ℚ)
    (Q : (nu : ℕ) → 0 < (nu : ℝ) → Prop) : Prop :=
  ∃ N : ℕ, ∀ nu : ℕ, N < nu → omega.den ∣ nu →
    ∀ hnu : 0 < (nu : ℝ), Q nu hnu

/-- Generic-cone suppliers are proved BEFORE selecting a common cone.
No selected-cone existence, Fredholm output or grade is assumed here. -/
def EventualFirstOrderContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℚ) (k : ℕ),
    3 ≤ k → birthTargetLowerResidue m < (omega : ℝ) →
    (omega : ℝ) ≤ birthTargetUpperResidue m →
      EventuallyCompatibleCone omega (fun nu hnu =>
        KnownConeConstraints m omega k nu ∧ FirstOrderAdmissibilityAt m hm nu hnu)

def EventualGraphOrderContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℚ) (k : ℕ),
    3 ≤ k → birthTargetLowerResidue m < (omega : ℝ) →
    (omega : ℝ) ≤ birthTargetUpperResidue m →
      ∀ homega : (omega : ℝ) ∈ birthTargetResidueInterval m,
        EventuallyCompatibleCone omega (fun nu hnu =>
          GraphOrderComparisonAt m hm nu hnu omega homega k)

/-- Separate finite-threshold assembly. Each premise names a separately tracked
research supplier; its proof does not take the selected cone as an input.
The eventual ASD/Sobolev supplier is joined only at its actual concrete API. -/
def Task0601AnalyticSelectorContract : Prop :=
  EventualFirstOrderContract → EventualGraphOrderContract → Task0601AnalyticExistence

def EventualFiniteBlockContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℚ),
    birthTargetLowerResidue m < (omega : ℝ) →
    (omega : ℝ) ≤ birthTargetUpperResidue m →
      EventuallyCompatibleCone omega (fun nu hnu => Task0609AnalyticOutputAt m hm nu hnu)

/-- The same actual minimal Hessian for an arbitrary native smooth family.
This is used for path-class index relations, not an arbitrary grading function. -/
def NativeFamilyMinimalAt (m nu : ℕ) (hnu : 0 < (nu : ℝ)) (z₀ : Circle)
    (B : KnotHolonomy.FullContracts20261013.HonestLift.NativeFamily (targetRepresentative m))
    (t : ℝ) :=
  minimalHessian (targetRepresentative m) hnu z₀ (B t).form (B t).mem_su2 (B t).smooth

/-- Literal ordinary weighted cylinder equation for the supplied genuine family. -/
def NativeFamilyWeightedGraphAt (m nu : ℕ) (hnu : 0 < (nu : ℝ)) (z₀ : Circle)
    (B : KnotHolonomy.FullContracts20261013.HonestLift.NativeFamily (targetRepresentative m))
    (epsilon : ℝ) (h : ℝ → ℝ) : Set (TargetYAt m nu × TargetYAt m nu) :=
  {uw | ∃ dt : TargetYAt m nu, TimeWeakDerivativeAt m nu uw.1 dt ∧
    ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ∃ hu : uw.1 t ∈ (NativeFamilyMinimalAt m nu hnu z₀ B t).domain,
        NativeFamilyMinimalAt m nu hnu z₀ B t ⟨uw.1 t,hu⟩ =
          uw.2 t - dt t + WeightDerivative epsilon h t • uw.1 t}

/-- The ordinary L2 adjoint relation, fixed before interpreting any cokernel. -/
def NativeFamilyAdjointGraphAt (m nu : ℕ) (hnu : 0 < (nu : ℝ)) (z₀ : Circle)
    (B : KnotHolonomy.FullContracts20261013.HonestLift.NativeFamily (targetRepresentative m))
    (epsilon : ℝ) (h : ℝ → ℝ) : Set (TargetYAt m nu × TargetYAt m nu) :=
  {vz | ∀ uw ∈ NativeFamilyWeightedGraphAt m nu hnu z₀ B epsilon h,
    ⟪uw.2,vz.1⟫_ℝ = ⟪uw.1,vz.2⟫_ℝ}

/-- A candidate integer belongs to this relation only if the EXACT native graph
has a closed densely defined Fredholm realization with that ordinary-adjoint
index. Existence and path-class invariance are output goals, never input fields. -/
def NativeFamilyIndexRelationAt (m nu : ℕ) (hnu : 0 < (nu : ℝ)) (z₀ : Circle)
    (B : KnotHolonomy.FullContracts20261013.HonestLift.NativeFamily (targetRepresentative m))
    (epsilon : ℝ) (h : ℝ → ℝ) (index : ℤ) : Prop :=
  ∃ P : LinearPMap (RingHom.id ℝ) (TargetYAt m nu) (TargetYAt m nu),
    (P.graph : Set (TargetYAt m nu × TargetYAt m nu)) =
      NativeFamilyWeightedGraphAt m nu hnu z₀ B epsilon h ∧
    IsClosed (P.graph : Set (TargetYAt m nu × TargetYAt m nu)) ∧
    Dense (P.domain : Set (TargetYAt m nu)) ∧ IsClosed (Set.range P) ∧
    FiniteDimensional ℝ P.toFun.ker ∧ FiniteDimensional ℝ P.adjoint.toFun.ker ∧
    PartialMapIndexAt m nu P = index

/-- The general-family graph is literally the already fixed retained graph.
No gauge, baseline, cone measure, time direction or sign is changed. -/
theorem nativeFamilyWeightedGraphAt_retained (m : ℕ) (hm : 2 ≤ m)
    (nu : ℕ) (hnu : 0 < (nu : ℝ)) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) (chi h : ℝ → ℝ) (epsilon : ℝ) :
    NativeFamilyWeightedGraphAt m nu hnu z₀
      (KnotHolonomy.FullContracts20261013.HonestLift.retainedFamily m hm lambda chi) epsilon h =
        WeightedCylinderGraphAt m hm nu hnu z₀ lambda chi epsilon h := rfl


/-- New generic-cone extension of 06.02. The old fixed targetConeIndex contract
remains unchanged. This coefficient retains the SAME full and scalar-reference
forms and uses the selected cone's actual physical coordinate norm. -/
def RetainedDifferenceCoefficientAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) :=
  nativeDifferenceCoefficient (targetRepresentative m)
    (RetainedFlatEndpoint m hm lambda) (targetFullResidueForm m hm lambda)
    (targetReferenceForm_mem_su2 m hm lambda.val) (targetFullResidueForm_mem_su2 m hm lambda)
    (targetReferenceForm_contMDiff m hm lambda.val) (targetFullResidueForm_contMDiff m hm lambda)
    (nu : ℝ) z₀

def FullCoefficientBoundAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) : Prop :=
  ∀ z₀ : Circle, ∃ C : ℝ, 0 ≤ C ∧ ∀ lambda : birthTargetResidueInterval m,
    ∀ᵐ x ∂patchedConeMeasure (targetRepresentative m) (nu : ℝ),
      ‖RetainedDifferenceCoefficientAt m hm nu z₀ lambda x‖ ≤ C

def FullCoefficientModulusAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) : Prop :=
  ∀ (z₀ : Circle) (eta : ℝ), 0 < eta → ∃ delta : ℝ, 0 < delta ∧
    ∀ lambda mu : birthTargetResidueInterval m, |mu.val - lambda.val| < delta →
      ∀ᵐ x ∂patchedConeMeasure (targetRepresentative m) (nu : ℝ),
        ‖RetainedDifferenceCoefficientAt m hm nu z₀ mu x -
          RetainedDifferenceCoefficientAt m hm nu z₀ lambda x‖ ≤ eta

def FullGraphContinuityAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ z₀ : Circle,
    ∃ F : birthTargetResidueInterval m → (BaselineGraphAt m hm nu hnu z₀ →L[ℝ] HilbertAt m nu),
      (∀ (lambda : birthTargetResidueInterval m) (u : BaselineGraphAt m hm nu hnu z₀),
        (nativeGraphValue (targetRepresentative m) hnu z₀
          (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth u,
          F lambda u) ∈ (MinimalAt m hm nu hnu z₀ lambda).graph) ∧ Continuous F

def CoefficientOutputAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  FullGraphContinuityAt m hm nu hnu ∧
    FullCoefficientBoundAt m hm nu ∧ FullCoefficientModulusAt m hm nu

/-- Separately owned 06.04 reference-family continuity, with the same literal
full retained reference rather than the radial singular model. -/
def ReferenceGraphContinuityAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ)
    (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ z₀ : Circle,
    ∃ R : birthTargetResidueInterval m → (BaselineGraphAt m hm nu hnu z₀ →L[ℝ] HilbertAt m nu),
      (∀ (lambda : birthTargetResidueInterval m) (u : BaselineGraphAt m hm nu hnu z₀),
        (nativeGraphValue (targetRepresentative m) hnu z₀
          (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth u,
          R lambda u) ∈ (ReferenceAt m hm nu hnu z₀ lambda).graph) ∧ Continuous R

/-- Pure assembly does not re-prove either endpoint's analytic continuity. -/
theorem spatialGraphContinuity_of_endpoints (m : ℕ) (hm : 2 ≤ m) (nu : ℕ)
    (hnu : 0 < (nu : ℝ)) (hF : FullGraphContinuityAt m hm nu hnu)
    (hR : ReferenceGraphContinuityAt m hm nu hnu) :
    SpatialGraphContinuityAt m hm nu hnu := by
  intro z₀
  obtain ⟨F,hFg,hFc⟩ := hF z₀
  obtain ⟨R,hRg,hRc⟩ := hR z₀
  exact ⟨F,R,hFc,hRc,fun lambda u => ⟨hFg lambda u,hRg lambda u⟩⟩

/-- New 05.06 generic-cone Hodge goal: the SAME original smooth U and B represent
both kernel and the original closed/exact meridional quotient class. -/
def FullOriginalHodgeAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (lambda : birthTargetResidueInterval m),
    let K := targetRepresentative m
    let nuR : ℝ := nu
    let A := targetFullResidueForm m hm lambda
    let hA := targetFullResidueForm_mem_su2 m hm lambda
    let hreg := targetFullResidueForm_contMDiff m hm lambda
    let T := MinimalAt m hm nu hnu z₀ lambda
    ∃ e : T.toFun.ker ≃ₗ[ℝ]
      (groupCohomology.H0 (adjointRep (FullHolonomy m hm lambda)) ×
        FullMeridionalSpace m hm lambda),
      ∀ u : T.toFun.ker,
        ∃ U : SmoothExtended K,
          ∃ hU : NativeMemL2 K nuR z₀ (smoothNativeField K U),
          ∃ B : complementOriginalClosedOneForms K A hA,
            toH K nuR z₀ (smoothNativeField K U) hU = ((u : T.domain) : HilbertAt m nu) ∧
            (originalPhysicalExtended K B.val).2 = U.2 ∧
            ((e u).2 : ComplementOriginalNativeDeRhamH1 K A hA hreg) =
              (complementOriginalExactOneForms K A hA hreg).mkQ B ∧
            (((groupCohomology.H0Iso (adjointRep (FullHolonomy m hm lambda))).toLinearEquiv
              (e u).1 : su2) = toActual (U.1 (targetBasepoint m)))


def ReferenceOriginalHodgeAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (lambda : birthTargetResidueInterval m),
    let K := targetRepresentative m
    let nuR : ℝ := nu
    let A := targetReferenceForm m hm lambda.val
    let hA := targetReferenceForm_mem_su2 m hm lambda.val
    let hreg := targetReferenceForm_contMDiff m hm lambda.val
    let T := ReferenceAt m hm nu hnu z₀ lambda
    ∃ e : T.toFun.ker ≃ₗ[ℝ]
      (groupCohomology.H0 (adjointRep (ReferenceHolonomy m hm lambda)) ×
        ReferenceMeridionalSpace m hm lambda),
      ∀ u : T.toFun.ker,
        ∃ U : SmoothExtended K,
          ∃ hU : NativeMemL2 K nuR z₀ (smoothNativeField K U),
          ∃ B : complementOriginalClosedOneForms K A hA,
            toH K nuR z₀ (smoothNativeField K U) hU = ((u : T.domain) : HilbertAt m nu) ∧
            (originalPhysicalExtended K B.val).2 = U.2 ∧
            ((e u).2 : ComplementOriginalNativeDeRhamH1 K A hA hreg) =
              (complementOriginalExactOneForms K A hA hreg).mkQ B ∧
            (((groupCohomology.H0Iso (adjointRep (ReferenceHolonomy m hm lambda))).toLinearEquiv
              (e u).1 : su2) = toActual (U.1 (targetBasepoint m)))

/-- Whole generic-cone 05.06 extension. No old nu_H theorem is reclassified as
this result. The baseline/full/reference kernel dimensions include finiteness. -/
def HodgeOutputAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  FullOriginalHodgeAt m hm nu hnu ∧ ReferenceOriginalHodgeAt m hm nu hnu ∧
    EndpointKernelDataAt m hm nu hnu

/-- These are actual definitional-specialization checks, not name comparisons. -/
theorem fullHodge_fixedCone :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      FullOriginalHodgeAt m hm (targetConeIndex m) (targetConeIndex_pos m hm)) ↔
      AnalyticHodge.FullOriginalHodge := Iff.rfl

theorem referenceHodge_fixedCone :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      ReferenceOriginalHodgeAt m hm (targetConeIndex m) (targetConeIndex_pos m hm)) ↔
      AnalyticReference.ReferenceOriginalHodge := Iff.rfl

theorem fullGraphContinuity_fixedCone :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      FullGraphContinuityAt m hm (targetConeIndex m) (targetConeIndex_pos m hm)) ↔
      AnalyticTarget.FullGraphContinuity := Iff.rfl

theorem coefficientBound_fixedCone :
    (∀ (m : ℕ) (hm : 2 ≤ m), FullCoefficientBoundAt m hm (targetConeIndex m)) ↔
      KnotHolonomy.ContractIntegration20261013.IndexCoefficient.FullRetainedCoefficientUniformBound :=
  Iff.rfl

theorem coefficientModulus_fixedCone :
    (∀ (m : ℕ) (hm : 2 ≤ m), FullCoefficientModulusAt m hm (targetConeIndex m)) ↔
      KnotHolonomy.ContractIntegration20261013.IndexCoefficient.FullRetainedCoefficientUniformModulus :=
  Iff.rfl

/-- Each per-cone contract is an additional subtask, with genuine primitive
operators already fixed independently of any common-cone existence theorem. -/
def Task0602PerConeContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℚ),
    birthTargetLowerResidue m < (omega : ℝ) →
    (omega : ℝ) ≤ birthTargetUpperResidue m →
      EventuallyCompatibleCone omega (fun nu hnu => CoefficientOutputAt m hm nu hnu)

def Task0506PerConeContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℚ),
    birthTargetLowerResidue m < (omega : ℝ) →
    (omega : ℝ) ≤ birthTargetUpperResidue m →
      EventuallyCompatibleCone omega (fun nu hnu => HodgeOutputAt m hm nu hnu)

def Task0604PerConeContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)),
    SpatialAnalyticDataAt m hm nu hnu → CoefficientOutputAt m hm nu hnu →
      EndpointKernelDataAt m hm nu hnu → TwoEndpointGapAt m hm nu hnu

def Task0605PerConeAnalyticContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)),
    SpatialAnalyticDataAt m hm nu hnu → CoefficientOutputAt m hm nu hnu →
      RetainedPathAnalyticAt m hm nu hnu

def Task0606PerConeContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)),
    SpatialAnalyticDataAt m hm nu hnu → RetainedPathAnalyticAt m hm nu hnu →
      FirstJetConstructionAt m hm nu hnu ∧ WeightedFirstDomainAt m hm nu hnu ∧
        WeightedAdjointIdentificationAt m hm nu hnu

def Task0608PerConeContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)),
    SpatialAnalyticDataAt m hm nu hnu → TwoEndpointGapAt m hm nu hnu →
    RetainedPathAnalyticAt m hm nu hnu → FirstJetConstructionAt m hm nu hnu →
    WeightedFirstDomainAt m hm nu hnu → WeightedAdjointIdentificationAt m hm nu hnu →
      EndInverseBoundsAt m hm nu hnu ∧ BoundedChamberFamilyAt m hm nu hnu

def Task0609PerConeAnalyticContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)),
    SpatialAnalyticDataAt m hm nu hnu → EndpointKernelDataAt m hm nu hnu →
    RetainedPathAnalyticAt m hm nu hnu → FredholmTransportAt m hm nu hnu →
      Task0609AnalyticOutputAt m hm nu hnu

def EventualSpatialContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℚ),
    birthTargetLowerResidue m < (omega : ℝ) →
    (omega : ℝ) ≤ birthTargetUpperResidue m →
      EventuallyCompatibleCone omega (fun nu hnu => SpatialClosureAt m hm nu hnu)

/-- This supplier is independent of a selected cone and of the endpoint gap.
It is not smuggled into the closure supplier or duplicated in 06.02. -/
def Task0604ReferenceContinuityContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℚ),
    birthTargetLowerResidue m < (omega : ℝ) →
    (omega : ℝ) ≤ birthTargetUpperResidue m →
      EventuallyCompatibleCone omega (fun nu hnu => ReferenceGraphContinuityAt m hm nu hnu)

open NativeDegreeZeroL2
open AnalyticOriginal AnalyticSmooth AnalyticTaskContracts

/-- 05.01 is an equation-level Euclidean statement, independent of cone choice.
All coefficient, right-hand-side, and weak-derivative binders remain unchanged. -/
abbrev Task0501GenericOutput : Prop :=
  KnotHolonomy.FrozenTasks20261013.Analytic.H2DerivativeBootstrap

/-- 05.02 uses only the actual connection and original closed/exact quotient;
it has no cone-index binder to change. -/
abbrev Task0502GenericOutput : Prop := AnalyticOriginal.FullMeridionalCompactRepresentative

/-- These existing 05.03 goals already quantify over arbitrary K, real nu > 0,
A, and all original local patches. No selected-cone assumption is added. -/
abbrev Task0503GenericOutput : Prop := AnalyticTaskContracts.Task0503Output

/-- Both 05.04 components already quantify over arbitrary K, real nu > 0 and
the SAME original H class. The exact-correction sign is unchanged. -/
abbrev Task0504GenericOutput : Prop := AnalyticTaskContracts.Task0504Output

theorem task0501Generic_reuse :
    Task0501GenericOutput ↔ AnalyticTaskContracts.Task0501Output := Iff.rfl

theorem task0502Generic_reuse :
    Task0502GenericOutput ↔ AnalyticTaskContracts.Task0502Output := Iff.rfl

theorem task0503Generic_reuse :
    Task0503GenericOutput ↔ AnalyticTaskContracts.Task0503Output := Iff.rfl

theorem task0504Generic_reuse :
    Task0504GenericOutput ↔ AnalyticTaskContracts.Task0504Output := Iff.rfl

/-- 04.06 extension at the chosen integer. The actual compact representative,
minimal-domain scalar witness, residual, and squared equation are retained. -/
def BaselineWeakScalarMinimalSupplierAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle)
    (B : complementOriginalClosedOneForms (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2)
    (hB : HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B.val x))) ,
    let K := targetRepresentative m
    let A := (targetBaseline m hm).form
    let hA := (targetBaseline m hm).mem_su2
    let hreg := (targetBaseline m hm).smooth
    let T := minimalHessian K hnu z₀ A hA hreg
    let b := originalPhysicalCompactCore K (nu : ℝ) z₀ B.val hB
    let f := compactCoreToH K z₀ hnu b
    ∃ s : T.domain,
      nativeDegreeZeroH K (nu : ℝ) (s : H K (nu : ℝ)) = s ∧
      nativeDegreeZeroH K (nu : ℝ) (f - T s) = 0 ∧
      (∃ hr : f - T s ∈ T.domain, T ⟨f - T s, hr⟩ = 0) ∧
      ∃ hTs : T s ∈ T.domain,
        T ⟨T s, hTs⟩ = compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg b)

/-- 04.06 extension at the chosen integer. The actual compact representative,
minimal-domain scalar witness, residual, and squared equation are retained. -/
def FullWeakScalarMinimalSupplierAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (B : complementOriginalClosedOneForms (targetRepresentative m)
      (targetFullResidueForm m hm lambda) (targetFullResidueForm_mem_su2 m hm lambda))
    (hB : HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B.val x))) ,
    let K := targetRepresentative m
    let A := targetFullResidueForm m hm lambda
    let hA := targetFullResidueForm_mem_su2 m hm lambda
    let hreg := targetFullResidueForm_contMDiff m hm lambda
    let T := minimalHessian K hnu z₀ A hA hreg
    let b := originalPhysicalCompactCore K (nu : ℝ) z₀ B.val hB
    let f := compactCoreToH K z₀ hnu b
    ∃ s : T.domain,
      nativeDegreeZeroH K (nu : ℝ) (s : H K (nu : ℝ)) = s ∧
      nativeDegreeZeroH K (nu : ℝ) (f - T s) = 0 ∧
      (∃ hr : f - T s ∈ T.domain, T ⟨f - T s, hr⟩ = 0) ∧
      ∃ hTs : T s ∈ T.domain,
        T ⟨T s, hTs⟩ = compactCoreToH K z₀ hnu (compactCoreHessian K z₀ hnu A hA hreg b)

/-- 04.06 extension at the chosen integer. The actual compact representative,
minimal-domain scalar witness, residual, and squared equation are retained. -/
def MeridionalWeakScalarMinimalSupplierAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle)
    (B : complementOriginalClosedOneForms (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2)
    (hB : (complementOriginalExactOneForms (targetRepresentative m)
      (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth).mkQ B ∈
      originalNativeMeridionalDeRham (targetRepresentative m) (targetBaseline m hm).form
        (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth (targetBaseline m hm).flat
        (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)) ,
    let K := targetRepresentative m
    let A := (targetBaseline m hm).form
    let hA := (targetBaseline m hm).mem_su2
    let hreg := (targetBaseline m hm).smooth
    let T := minimalHessian K hnu z₀ A hA hreg
    ∃ B' : complementOriginalClosedOneForms K A hA,
      ∃ hcompact : HasCompactSupport (fun x => (show ComplementCoordinates →L[ℝ] su2 from B'.val x)),
        (complementOriginalExactOneForms K A hA hreg).mkQ B' =
          (complementOriginalExactOneForms K A hA hreg).mkQ B ∧
        let b := originalPhysicalCompactCore K (nu : ℝ) z₀ B'.val hcompact
        let f := compactCoreToH K z₀ hnu b
        f ∈ T.domain ∧
        ∃ s : T.domain,
          nativeDegreeZeroH K (nu : ℝ)
            (s : H K (nu : ℝ)) = s ∧
          nativeDegreeZeroH K (nu : ℝ) (f - T s) = 0 ∧
          (∃ hr : f - T s ∈ T.domain, T ⟨f - T s, hr⟩ = 0) ∧
          ∃ hTs : T s ∈ T.domain,
            T ⟨T s, hTs⟩ = compactCoreToH K z₀ hnu
              (compactCoreHessian K z₀ hnu A hA hreg b)

/-- 05.05 extension retaining the literal original closed/exact quotient.
No boundary regularity, exact-potential L2 norm, or compact support is an input. -/
def FullKernelMeridionalRepresentativeAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (lambda : birthTargetResidueInterval m),
    let K := targetRepresentative m
    let nuR : ℝ := nu
    let A := targetFullResidueForm m hm lambda
    let hA := targetFullResidueForm_mem_su2 m hm lambda
    let hreg := targetFullResidueForm_contMDiff m hm lambda
    let hflat := targetFullNativeForm_flat m hm (targetFullResidueParameter m hm lambda)
    let T := MinimalAt m hm nu hnu z₀ lambda
    ∀ u : T.domain, T u = 0 → nativeDegreeZeroH K nuR (u : H K nuR) = 0 →
      ∃ B : complementOriginalClosedOneForms K A hA,
        ∃ hB : NativeMemL2 K nuR z₀ (smoothNativeField K (originalPhysicalExtended K B.val)),
          toH K nuR z₀ (smoothNativeField K (originalPhysicalExtended K B.val)) hB = u ∧
          (complementOriginalExactOneForms K A hA hreg).mkQ B ∈
            originalNativeMeridionalDeRham K A hA hreg hflat
              (targetBasepoint m) (targetReferencePaths m) (targetBasedMeridian m)

/-- 05.05 extension retaining the literal original closed/exact quotient.
No boundary regularity, exact-potential L2 norm, or compact support is an input. -/
def FullExactKernelZeroAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (lambda : birthTargetResidueInterval m),
    let K := targetRepresentative m
    let nuR : ℝ := nu
    let A := targetFullResidueForm m hm lambda
    let hA := targetFullResidueForm_mem_su2 m hm lambda
    let hreg := targetFullResidueForm_contMDiff m hm lambda
    let T := MinimalAt m hm nu hnu z₀ lambda
    ∀ (B : complementOriginalClosedOneForms K A hA)
      (hB : NativeMemL2 K nuR z₀ (smoothNativeField K (originalPhysicalExtended K B.val))),
      let u := toH K nuR z₀ (smoothNativeField K (originalPhysicalExtended K B.val)) hB
      ∀ hu : u ∈ T.domain, T ⟨u, hu⟩ = 0 →
        (complementOriginalExactOneForms K A hA hreg).mkQ B = 0 → u = 0

def FullKernelValuesAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) : Submodule ℝ (HilbertAt m nu) :=
  (MinimalAt m hm nu hnu z₀ lambda).toFun.ker.map
    (MinimalAt m hm nu hnu z₀ lambda).domain.subtype

def FullScalarKernelAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) : Submodule ℝ (HilbertAt m nu) :=
  FullKernelValuesAt m hm nu hnu z₀ lambda ⊓
    LinearMap.ker ((nativeDegreeZeroH (targetRepresentative m) (nu : ℝ) -
      ContinuousLinearMap.id ℝ (HilbertAt m nu)).toLinearMap)

/-- 05.05 scalar comparison at the same selected cone. The H0 map is pinned
by a smooth parallel scalar representative and toActual at targetBasepoint. -/
def FullScalarKernelH0ComparisonAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (lambda : birthTargetResidueInterval m),
    let K := targetRepresentative m
    let nuR : ℝ := nu
    let A := targetFullResidueForm m hm lambda
    let hA := targetFullResidueForm_mem_su2 m hm lambda
    let hreg := targetFullResidueForm_contMDiff m hm lambda
    ∃ e : FullScalarKernelAt m hm nu hnu z₀ lambda ≃ₗ[ℝ]
      groupCohomology.H0 (adjointRep (FullHolonomy m hm lambda)),
      ∀ u : FullScalarKernelAt m hm nu hnu z₀ lambda,
        ∃ σ : ConeSmoothSection K HilbertSU2,
          ∃ hσ : NativeMemL2 K nuR z₀ (smoothNativeField K (σ, 0)),
            toH K nuR z₀ (smoothNativeField K (σ, 0)) hσ = (u : HilbertAt m nu) ∧
            nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
              (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) σ = 0 ∧
            (((groupCohomology.H0Iso (adjointRep (FullHolonomy m hm lambda))).toLinearEquiv
              (e u) : su2) = toActual (σ (targetBasepoint m)))

def ReferenceKernelValuesAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) : Submodule ℝ (HilbertAt m nu) :=
  (ReferenceAt m hm nu hnu z₀ lambda).toFun.ker.map
    (ReferenceAt m hm nu hnu z₀ lambda).domain.subtype

def ReferenceScalarKernelAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) (z₀ : Circle)
    (lambda : birthTargetResidueInterval m) : Submodule ℝ (HilbertAt m nu) :=
  ReferenceKernelValuesAt m hm nu hnu z₀ lambda ⊓
    LinearMap.ker ((nativeDegreeZeroH (targetRepresentative m) (nu : ℝ) -
      ContinuousLinearMap.id ℝ (HilbertAt m nu)).toLinearMap)

/-- 05.05 scalar comparison at the same selected cone. The H0 map is pinned
by a smooth parallel scalar representative and toActual at targetBasepoint. -/
def ReferenceScalarKernelH0ComparisonAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (lambda : birthTargetResidueInterval m),
    let K := targetRepresentative m
    let nuR : ℝ := nu
    let A := targetReferenceForm m hm lambda.val
    let hA := targetReferenceForm_mem_su2 m hm lambda.val
    let hreg := targetReferenceForm_contMDiff m hm lambda.val
    ∃ e : ReferenceScalarKernelAt m hm nu hnu z₀ lambda ≃ₗ[ℝ]
      groupCohomology.H0 (adjointRep (ReferenceHolonomy m hm lambda)),
      ∀ u : ReferenceScalarKernelAt m hm nu hnu z₀ lambda,
        ∃ σ : ConeSmoothSection K HilbertSU2,
          ∃ hσ : NativeMemL2 K nuR z₀ (smoothNativeField K (σ, 0)),
            toH K nuR z₀ (smoothNativeField K (σ, 0)) hσ = (u : HilbertAt m nu) ∧
            nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
              (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) σ = 0 ∧
            (((groupCohomology.H0Iso (adjointRep (ReferenceHolonomy m hm lambda))).toLinearEquiv
              (e u) : su2) = toActual (σ (targetBasepoint m)))

/-- Exact old fixed-cone proposition, by definitional specialization only. -/
theorem baselineWeakScalar_fixedCone :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      BaselineWeakScalarMinimalSupplierAt m hm (targetConeIndex m) (targetConeIndex_pos m hm)) ↔
      AnalyticTaskContracts.BaselineWeakScalarMinimalSupplier := Iff.rfl

/-- Exact old fixed-cone proposition, by definitional specialization only. -/
theorem fullWeakScalar_fixedCone :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      FullWeakScalarMinimalSupplierAt m hm (targetConeIndex m) (targetConeIndex_pos m hm)) ↔
      AnalyticTaskContracts.FullWeakScalarMinimalSupplier := Iff.rfl

/-- Exact old fixed-cone proposition, by definitional specialization only. -/
theorem meridionalWeakScalar_fixedCone :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      MeridionalWeakScalarMinimalSupplierAt m hm (targetConeIndex m) (targetConeIndex_pos m hm)) ↔
      AnalyticTaskContracts.MeridionalWeakScalarMinimalSupplier := Iff.rfl

/-- Exact old fixed-cone proposition, by definitional specialization only. -/
theorem fullKernelMeridional_fixedCone :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      FullKernelMeridionalRepresentativeAt m hm (targetConeIndex m) (targetConeIndex_pos m hm)) ↔
      AnalyticOriginal.FullKernelMeridionalRepresentative := Iff.rfl

/-- Exact old fixed-cone proposition, by definitional specialization only. -/
theorem fullExactKernelZero_fixedCone :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      FullExactKernelZeroAt m hm (targetConeIndex m) (targetConeIndex_pos m hm)) ↔
      AnalyticOriginal.FullExactKernelZero := Iff.rfl

/-- Exact old fixed-cone proposition, by definitional specialization only. -/
theorem fullScalarKernelH0_fixedCone :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      FullScalarKernelH0ComparisonAt m hm (targetConeIndex m) (targetConeIndex_pos m hm)) ↔
      AnalyticHodge.FullScalarKernelH0Comparison := Iff.rfl

/-- Exact old fixed-cone proposition, by definitional specialization only. -/
theorem referenceScalarKernelH0_fixedCone :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      ReferenceScalarKernelH0ComparisonAt m hm (targetConeIndex m) (targetConeIndex_pos m hm)) ↔
      AnalyticReference.ReferenceScalarKernelH0Comparison := Iff.rfl

/-- Generic 04.06 supplier packet. These are genuine targets, not axioms.
05.06 consumes only FullWeakScalarMinimalSupplierAt from this packet. -/
def Task0406OutputAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  BaselineWeakScalarMinimalSupplierAt m hm nu hnu ∧
  FullWeakScalarMinimalSupplierAt m hm nu hnu ∧
  MeridionalWeakScalarMinimalSupplierAt m hm nu hnu

/-- Generic 05.05 output with the identical four original obligations. -/
def Task0505OutputAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  FullKernelMeridionalRepresentativeAt m hm nu hnu ∧ FullExactKernelZeroAt m hm nu hnu ∧
  FullScalarKernelH0ComparisonAt m hm nu hnu ∧ ReferenceScalarKernelH0ComparisonAt m hm nu hnu

theorem task0505_fixedCone :
    (∀ (m : ℕ) (hm : 2 ≤ m),
      Task0505OutputAt m hm (targetConeIndex m) (targetConeIndex_pos m hm)) ↔
      AnalyticTaskContracts.Task0505Output := by
  constructor
  · intro h
    exact ⟨fun m hm => (h m hm).1,
      fun m hm => (h m hm).2.1,
      fun m hm => (h m hm).2.2.1,
      fun m hm => (h m hm).2.2.2⟩
  · rintro ⟨hmer,hexact,hfull,href⟩ m hm
    exact ⟨hmer m hm,hexact m hm,hfull m hm,href m hm⟩

/-- Same old 05.06 upstream obligations at the supplied cone. SpatialClosureAt
is additionally explicit because HodgeOutputAt demands FINITENESS, whereas the
old output had only finrank numerals. No generic supplier is inferred from an
old fixed-cone proof. Every unproved proposition here is owned upstream. -/
def Task0506GenericInputAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ)
    (hnu : 0 < (nu : ℝ)) : Prop :=
  SpatialClosureAt m hm nu hnu ∧ Task0502GenericOutput ∧
  FullWeakScalarMinimalSupplierAt m hm nu hnu ∧
  AnalyticTaskContracts.NativeKernelAllOrdersGoal ∧ Task0504GenericOutput ∧
  Task0505OutputAt m hm nu hnu

/-- Conditional assembly TARGET only. Proving this implication still leaves
its actual upstream generic-cone suppliers to be proved and discharged. -/
def Task0506GenericAssemblyContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)),
    Task0506GenericInputAt m hm nu hnu → HodgeOutputAt m hm nu hnu


/-- New 04.06 eventual supplier target. It is stated before any common-cone
selection and retains all three original weak-minimal supplier outputs. -/
def Task0406PerConeContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℚ),
    birthTargetLowerResidue m < (omega : ℝ) →
    (omega : ℝ) ≤ birthTargetUpperResidue m →
      EventuallyCompatibleCone omega (fun nu hnu => Task0406OutputAt m hm nu hnu)

/-- New 05.05 eventual OUTPUT target. Its producer uses the already generic
05.03 kernel regularity and 05.04 same-class smooth-representative obligations.
Those still require their actual proofs; this definition supplies neither.
There is no selected-cone, Hodge, or endpoint-gap premise. -/
def Task0505PerConeContract : Prop :=
  ∀ (m : ℕ) (hm : 2 ≤ m) (omega : ℚ),
    birthTargetLowerResidue m < (omega : ℝ) →
    (omega : ℝ) ≤ birthTargetUpperResidue m →
      EventuallyCompatibleCone omega (fun nu hnu => Task0505OutputAt m hm nu hnu)

/-- Exact dispatch inputs for the generic weak-minimal supplier. The already
proved degree/core algebra remains ordinary source imports; analytic closure
at the newly chosen cone is a separately tracked mathematical premise. -/
def Task0406EventualAssemblyContract : Prop :=
  EventualSpatialContract → Task0406PerConeContract

/-- Exact dispatch inputs for generic kernel/meridional and H0 comparison.
These are existing generic regularity/exact-correction goals, not properties
silently installed on a new cone or on a supplied connection structure. -/
def Task0505EventualAssemblyContract : Prop :=
  EventualSpatialContract → Task0503GenericOutput → Task0504GenericOutput →
    Task0505PerConeContract

/-- The finite-threshold Hodge assembly exposes each actual generic supplier.
No selected common cone or later grading result is an input. -/
def Task0506EventualAssemblyContract : Prop :=
  EventualSpatialContract → Task0406PerConeContract → Task0502GenericOutput →
  AnalyticTaskContracts.NativeKernelAllOrdersGoal → Task0504GenericOutput →
  Task0505PerConeContract → Task0506GenericAssemblyContract → Task0506PerConeContract

/-- Exact inputs for the first-order eventual aggregate consumed by06.01.
Only finite-threshold assembly and the already typed per-cone implications
are requested here; none of the research suppliers is assumed by definition. -/
def EventualFirstOrderAssemblyContract : Prop :=
  EventualSpatialContract → Task0602PerConeContract → Task0506PerConeContract →
  Task0604ReferenceContinuityContract → Task0604PerConeContract →
  Task0605PerConeAnalyticContract → Task0606PerConeContract → Task0608PerConeContract →
    EventualFirstOrderContract

end KnotHolonomy.FullContracts20261013.IndexContracts

