import KnotHolonomy.ProofContracts20261013.ConeCylinder
import KnotHolonomy.ProofContracts20261013.AnalyticCylinderDomain
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeLargeIntegerCone
import KnotHolonomy.Analysis.FredholmIndexConstancy

/-! Actual first-order domains, constant-end inverses and finite spectral blocks
at ONE specified cone. These are concrete definitions and theorem goals. No
closedness, Fredholmness, spectral gap or domain estimate is an input field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.FullContracts20261013.AnalyticDomains
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.ProofContracts20261013
open ConeSpatial ConeCylinder AnalyticPath AnalyticRetainedPath AnalyticRetainedCylinder

abbrev BaselineAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) :=
  minimalHessian (targetRepresentative m) hnu z₀
    (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth

abbrev ReferenceAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) :=
  minimalHessian (targetRepresentative m) hnu z₀
    (targetReferenceForm m hm lambda.val) (targetReferenceForm_mem_su2 m hm lambda.val)
    (targetReferenceForm_contMDiff m hm lambda.val)

abbrev BaselineGraphAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) :=
  NativeGraphDomain (targetRepresentative m) hnu z₀
    (targetBaseline m hm).form (targetBaseline m hm).mem_su2 (targetBaseline m hm).smooth

/-- The literal value/time-derivative/baseline-spatial-output relation. -/
def FirstJetRelationAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) (u dt spatial : TargetYAt m nu) : Prop :=
  TimeWeakDerivativeAt m nu u dt ∧
    ∀ᵐ t : ℝ ∂(volume : Measure ℝ), (u t, spatial t) ∈ (BaselineAt m hm nu hnu z₀).graph

def FirstJetSetAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) : Set (TargetYAt m nu × TargetYAt m nu × TargetYAt m nu) :=
  {u | FirstJetRelationAt m hm nu hnu z₀ u.1 u.2.1 u.2.2}

/-- Canonical closed graph completion in the actual three L2 jet factors.
No worker chooses a replacement Banach carrier. Equality with the literal weak
jet relation is a separate output in FirstJetConstructionAt. -/
def FirstJetSpaceAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) : ClosedSubmodule ℝ (TargetYAt m nu × TargetYAt m nu × TargetYAt m nu) :=
  Submodule.closure (Submodule.span ℝ (FirstJetSetAt m hm nu hnu z₀))

def FirstDomainAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) : Set (TargetYAt m nu) :=
  {u | ∃ dt spatial : TargetYAt m nu, FirstJetRelationAt m hm nu hnu z₀ u dt spatial}

/-- Closure/linearity/uniqueness are outputs on the already fixed relation. -/
def FirstJetConstructionAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ z₀ : Circle,
    (∀ u dt dt' : TargetYAt m nu,
      TimeWeakDerivativeAt m nu u dt → TimeWeakDerivativeAt m nu u dt' → dt = dt') ∧
    (FirstJetSpaceAt m hm nu hnu z₀ :
      Set (TargetYAt m nu × TargetYAt m nu × TargetYAt m nu)) =
        FirstJetSetAt m hm nu hnu z₀

/-- Same-cone counterpart of the original 06.06 first-domain/norm goal. -/
def WeightedFirstDomainAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (chi h : ℝ → ℝ) (epsilon : ℝ),
    CutoffConditions chi → WeightProfile h → 0 < epsilon →
      WeightedCylinderDomainAt m hm nu hnu z₀ lambda chi epsilon h =
        FirstDomainAt m hm nu hnu z₀ ∧
      ∃ C : ℝ, 0 < C ∧ ∀ u dt spatial w : TargetYAt m nu,
        FirstJetRelationAt m hm nu hnu z₀ u dt spatial →
        (u,w) ∈ WeightedCylinderGraphAt m hm nu hnu z₀ lambda chi epsilon h →
          max ‖u‖ (max ‖dt‖ ‖spatial‖) ≤ C * max ‖u‖ ‖w‖ ∧
          max ‖u‖ ‖w‖ ≤ C * max ‖u‖ (max ‖dt‖ ‖spatial‖)

/-- Both signs describe the actual ordinary operator and its formal adjoint.
`shift` is +epsilon at the left full end and -epsilon at the right reference. -/
def ConstantEndEquation (m nu : ℕ)
    (T : LinearPMap (RingHom.id ℝ) (HilbertAt m nu) (HilbertAt m nu))
    (sign shift : ℝ) (u dt spatial f : TargetYAt m nu) : Prop :=
  TimeWeakDerivativeAt m nu u dt ∧
    (∀ᵐ t : ℝ ∂(volume : Measure ℝ), (u t,spatial t) ∈ T.graph) ∧
    f = sign • dt + spatial + shift • u

/-- The R3-prime inverse and all three explicit L2 estimates. The inverse is
an actual bounded map into the value/time/spatial jet product, not supplied data.
Uniqueness for every weak solution states the second inverse identity. -/
def ConstantEndInverse (m nu : ℕ)
    (T : LinearPMap (RingHom.id ℝ) (HilbertAt m nu) (HilbertAt m nu))
    (sign shift delta : ℝ) : Prop :=
  ∃ R : TargetYAt m nu →L[ℝ] (TargetYAt m nu × TargetYAt m nu × TargetYAt m nu),
    (∀ f : TargetYAt m nu,
      ConstantEndEquation m nu T sign shift (R f).1 (R f).2.1 (R f).2.2 f ∧
      ‖(R f).1‖ ≤ delta⁻¹ * ‖f‖ ∧
      ‖(R f).2.1‖ ≤ ‖f‖ ∧
      ‖(R f).2.2 + shift • (R f).1‖ ≤ ‖f‖) ∧
    ∀ u dt spatial f : TargetYAt m nu,
      ConstantEndEquation m nu T sign shift u dt spatial f →
        R f = (u,dt,spatial)

/-- Spectral-gap inequality on the literal shifted minimal domain. -/
def ShiftedGap (m nu : ℕ)
    (T : LinearPMap (RingHom.id ℝ) (HilbertAt m nu) (HilbertAt m nu))
    (shift delta : ℝ) : Prop :=
  ∀ u : T.domain, delta * ‖(u : HilbertAt m nu)‖ ≤
    ‖T u + shift • (u : HilbertAt m nu)‖

/-- One strict chamber, one epsilon interval, both retained endpoints, both
ordinary time-derivative signs, and the exact R3-prime constants. -/
def EndInverseBoundsAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (lambda₁ : birthTargetResidueInterval m),
    birthTargetLowerResidue m < lambda₁.val →
      ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ epsilon : ℝ,
        0 < epsilon → epsilon < epsilon₀ → ∃ delta : ℝ, 0 < delta ∧
          ∀ lambda : birthTargetResidueInterval m, lambda₁.val ≤ lambda.val →
            ShiftedGap m nu (MinimalAt m hm nu hnu z₀ lambda) epsilon delta ∧
            ShiftedGap m nu (ReferenceAt m hm nu hnu z₀ lambda) (-epsilon) delta ∧
            ∀ sign : ℝ, (sign = 1 ∨ sign = -1) →
              ConstantEndInverse m nu (MinimalAt m hm nu hnu z₀ lambda) sign epsilon delta ∧
              ConstantEndInverse m nu (ReferenceAt m hm nu hnu z₀ lambda) sign (-epsilon) delta

/-- Actual bounded realizations on ONE closed first-jet submodule. Its index
must agree with the literal partial-map index; Fredholmness is an output. -/
def BoundedChamberFamilyAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (lambda₁ : birthTargetResidueInterval m) (chi h : ℝ → ℝ),
    birthTargetLowerResidue m < lambda₁.val → CutoffConditions chi → WeightProfile h →
      let J := FirstJetSpaceAt m hm nu hnu z₀
      (J : Set (TargetYAt m nu × TargetYAt m nu × TargetYAt m nu)) =
        FirstJetSetAt m hm nu hnu z₀ ∧
        ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ epsilon : ℝ,
          0 < epsilon → epsilon < epsilon₀ →
            ∃ F : birthTargetResidueInterval m → (J →L[ℝ] TargetYAt m nu),
              Continuous F ∧ ∀ lambda : birthTargetResidueInterval m,
                lambda₁.val ≤ lambda.val →
                  (F lambda).IsFredholm ∧
                  (∀ u : J, ((u : TargetYAt m nu × TargetYAt m nu × TargetYAt m nu).1,
                    F lambda u) ∈ WeightedCylinderGraphAt m hm nu hnu z₀ lambda chi epsilon h) ∧
                  (∀ u w : TargetYAt m nu,
                    (u,w) ∈ WeightedCylinderGraphAt m hm nu hnu z₀ lambda chi epsilon h →
                    ∃ j : J, (j : TargetYAt m nu × TargetYAt m nu × TargetYAt m nu).1 = u ∧
                      F lambda j = w) ∧
                  ∃ P : LinearPMap (RingHom.id ℝ) (TargetYAt m nu) (TargetYAt m nu),
                    RealizesWeightedFredholmAt m hm nu hnu z₀ lambda chi h epsilon P ∧
                      (F lambda).index = PartialMapIndexAt m nu P

/-- The finite birth block is the actual kernel-value submodule. -/
def BirthKernelAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) : Submodule ℝ (HilbertAt m nu) :=
  (BaselineAt m hm nu hnu z₀).toFun.ker.map (BaselineAt m hm nu hnu z₀).domain.subtype

/-- A low spectral subspace is fixed by the actual operator's real eigenvectors.
Compact resolvent/pure-point completeness is a theorem obligation, not an input. -/
def LowSpectralSpace (m nu : ℕ)
    (T : LinearPMap (RingHom.id ℝ) (HilbertAt m nu) (HilbertAt m nu))
    (radius : ℝ) : Submodule ℝ (HilbertAt m nu) :=
  Submodule.span ℝ {u | ∃ eigenvalue : ℝ, |eigenvalue| < radius ∧
    ∃ hu : u ∈ T.domain, T ⟨u,hu⟩ = eigenvalue • u}

/-- The full actual real eigenspace span. Density is an explicit spectral
completeness obligation; LowSpectralSpace alone is not a spectral theorem. -/
def EigenvectorSpan (m nu : ℕ)
    (T : LinearPMap (RingHom.id ℝ) (HilbertAt m nu) (HilbertAt m nu)) :
    Submodule ℝ (HilbertAt m nu) :=
  Submodule.span ℝ {u | ∃ eigenvalue : ℝ,
    ∃ hu : u ∈ T.domain, T ⟨u,hu⟩ = eigenvalue • u}

/-- Exact real spectral-calculus specification: complete eigenvectors and the
indicator action of the projection on every genuine eigenvector. This makes
the bounded projection unique and prevents an incomplete-eigenvector proxy.
Equivalence to a complex Riesz-contour construction can be proved from these
outputs; no such unproved equivalence is supplied as an input. -/
def EigenSpectralProjection (m nu : ℕ)
    (T : LinearPMap (RingHom.id ℝ) (HilbertAt m nu) (HilbertAt m nu))
    (radius : ℝ) (P : HilbertAt m nu →L[ℝ] HilbertAt m nu) : Prop :=
  IsClosed (T.graph : Set (HilbertAt m nu × HilbertAt m nu)) ∧
    Dense (T.domain : Set (HilbertAt m nu)) ∧ T.adjoint = T ∧
    (EigenvectorSpan m nu T).topologicalClosure = ⊤ ∧
    ∀ (u : HilbertAt m nu) (eigenvalue : ℝ) (hu : u ∈ T.domain),
      T ⟨u,hu⟩ = eigenvalue • u →
        P u = if |eigenvalue| < radius then u else 0

def OrthogonalProjectionOnto (m nu : ℕ) (S : Submodule ℝ (HilbertAt m nu))
    (P : HilbertAt m nu →L[ℝ] HilbertAt m nu) : Prop :=
  (Set.range P = (S : Set (HilbertAt m nu))) ∧
    (∀ u, P (P u) = P u) ∧
    ∀ u v, ⟪P u,v⟫_ℝ = ⟪u,P v⟫_ℝ

/-- Actual baseline and perturbed spectral projections, pinned by their ranges.
The near-birth claim is uniform in cylinder time and preserves the original
baseline graph domain. No arbitrary three-dimensional vector space is used. -/
def FiniteBirthBlockAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (chi : ℝ → ℝ), CutoffConditions chi →
    FiniteDimensional ℝ (BirthKernelAt m hm nu hnu z₀) ∧
    Module.finrank ℝ (BirthKernelAt m hm nu hnu z₀) = 3 ∧
    ∃ (radius : ℝ) (P₀ : HilbertAt m nu →L[ℝ] HilbertAt m nu),
      0 < radius ∧ OrthogonalProjectionOnto m nu (BirthKernelAt m hm nu hnu z₀) P₀ ∧
      EigenSpectralProjection m nu (BaselineAt m hm nu hnu z₀) radius P₀ ∧
      LowSpectralSpace m nu (BaselineAt m hm nu hnu z₀) (2 * radius) =
        BirthKernelAt m hm nu hnu z₀ ∧
      ∀ eta : ℝ, 0 < eta → ∃ delta : ℝ, 0 < delta ∧
        ∀ lambda : birthTargetResidueInterval m,
          |lambda.val - birthTargetLowerResidue m| < delta →
          ∀ t : ℝ, ∃ P : HilbertAt m nu →L[ℝ] HilbertAt m nu,
            OrthogonalProjectionOnto m nu
              (LowSpectralSpace m nu (RetainedCutoffMinimalAt m hm nu hnu z₀ lambda chi t) radius) P ∧
            EigenSpectralProjection m nu (RetainedCutoffMinimalAt m hm nu hnu z₀ lambda chi t) radius P ∧
            FiniteDimensional ℝ
              (LowSpectralSpace m nu (RetainedCutoffMinimalAt m hm nu hnu z₀ lambda chi t) radius) ∧
            Module.finrank ℝ
              (LowSpectralSpace m nu (RetainedCutoffMinimalAt m hm nu hnu z₀ lambda chi t) radius) = 3 ∧
            ‖P - P₀‖ < min eta 1 ∧
            ∀ u : HilbertAt m nu, u ∈ (BaselineAt m hm nu hnu z₀).domain →
              P u ∈ (BaselineAt m hm nu hnu z₀).domain

/-- 06.08 complete first-order analytic output, including the previously
unstated constant-end quantitative inverses and bounded-family index bridge. -/
def FredholmTransportAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  FirstJetConstructionAt m hm nu hnu ∧ WeightedFirstDomainAt m hm nu hnu ∧
  WeightedAdjointIdentificationAt m hm nu hnu ∧
  EndInverseBoundsAt m hm nu hnu ∧ BoundedChamberFamilyAt m hm nu hnu

end KnotHolonomy.FullContracts20261013.AnalyticDomains
