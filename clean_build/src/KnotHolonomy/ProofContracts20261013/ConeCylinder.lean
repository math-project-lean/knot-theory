import KnotHolonomy.ProofContracts20261013.ConeSpatial
import KnotHolonomy.ProofContracts20261013.AnalyticIndex

/-!
Actual first-order cylinder carriers at a specified positive cone integer.
The connection path, cutoff and weight are exactly the retained ones already
used by AnalyticRetainedCylinder. Only the spatial cone measure is parameterized.
All analytic output declarations below are propositions to prove, not results or
fields of a supplied admissibility structure. No ASD grading is defined here.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff SchwartzMap InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace KnotHolonomy.ProofContracts20261013.ConeCylinder
open KnotHolonomy.Handoff20261011
open ActualTargetBirthInputs TargetConvention
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SingularAnalysis SingularAnalysis.FixedCone SU2HilbertTrace SU2OneForm
open FixedConeBridge FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection
open ConeSpatial AnalyticPath AnalyticRetainedPath AnalyticRetainedCylinder

/-- Actual unweighted time L2, with the same chosen cone in every spatial value. -/
abbrev TargetYAt (m nu : ℕ) := Lp (HilbertAt m nu) 2 (volume : Measure ℝ)

/-- The same retained A_lambda-to-R_lambda path, realized by the original minimal
compact closure at the explicitly selected positive cone. The connection itself
is reused verbatim and is independent of the cone integer. -/
def RetainedCutoffMinimalAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ) (t : ℝ) :
    LinearPMap (RingHom.id ℝ) (HilbertAt m nu) (HilbertAt m nu) :=
  minimalHessian (targetRepresentative m) hnu z₀
    (RetainedCutoffConnection m hm lambda chi t)
    (nativeAffineConnection_mem_su2 (targetRepresentative m) (RetainedFlatEndpoint m hm lambda)
      (targetFullResidueForm m hm lambda)
      (targetReferenceForm_mem_su2 m hm lambda.val)
      (targetFullResidueForm_mem_su2 m hm lambda) (1 - chi t))
    (nativeAffineConnection_contMDiff (targetRepresentative m) (RetainedFlatEndpoint m hm lambda)
      (targetFullResidueForm m hm lambda)
      (targetReferenceForm_contMDiff m hm lambda.val)
      (targetFullResidueForm_contMDiff m hm lambda) (1 - chi t))

/-- Weak time derivative against actual compactly supported Schwartz tests and
all vectors in the same spatial Hilbert space. -/
def TimeWeakDerivativeAt (m nu : ℕ) (u v : TargetYAt m nu) : Prop :=
  ∀ phi : 𝓢(ℝ, ℝ), HasCompactSupport (phi : ℝ → ℝ) →
    ∀ b : HilbertAt m nu,
      (∫ t : ℝ, deriv (phi : ℝ → ℝ) t * ⟪u t, b⟫_ℝ) =
        -(∫ t : ℝ, phi t * ⟪v t, b⟫_ℝ)

/-- Exact conjugated graph of +du/dt + T_nu(t)u - epsilon*hprime*u.
The derivative and output must both lie in this actual time L2. -/
def WeightedCylinderGraphAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ)
    (epsilon : ℝ) (h : ℝ → ℝ) : Set (TargetYAt m nu × TargetYAt m nu) :=
  {uw | ∃ v : TargetYAt m nu, TimeWeakDerivativeAt m nu uw.1 v ∧
    ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ∃ hu : uw.1 t ∈ (RetainedCutoffMinimalAt m hm nu hnu z₀ lambda chi t).domain,
        RetainedCutoffMinimalAt m hm nu hnu z₀ lambda chi t ⟨uw.1 t, hu⟩ =
          uw.2 t - v t + WeightDerivative epsilon h t • uw.1 t}

/-- Literal input projection of the specified weighted graph. -/
def WeightedCylinderDomainAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ)
    (epsilon : ℝ) (h : ℝ → ℝ) : Set (TargetYAt m nu) :=
  {u | ∃ w : TargetYAt m nu,
    (u, w) ∈ WeightedCylinderGraphAt m hm nu hnu z₀ lambda chi epsilon h}

/-- Ordinary real Hilbert adjoint relation of the exact graph, after weight
conjugation into the unchanged unweighted time L2. -/
def WeightedAdjointGraphAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ))
    (z₀ : Circle) (lambda : birthTargetResidueInterval m) (chi : ℝ → ℝ)
    (epsilon : ℝ) (h : ℝ → ℝ) : Set (TargetYAt m nu × TargetYAt m nu) :=
  {vz | ∀ uw ∈ WeightedCylinderGraphAt m hm nu hnu z₀ lambda chi epsilon h,
    ⟪uw.2, vz.1⟫_ℝ = ⟪uw.1, vz.2⟫_ℝ}

/-- Candidate formal graph -du/dt + T_nu(t)u - epsilon*hprime*u.
Equality with the ordinary adjoint relation is a separate analytic obligation. -/
def WeightedFormalAdjointGraphAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ)
    (hnu : 0 < (nu : ℝ)) (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (chi : ℝ → ℝ) (epsilon : ℝ) (h : ℝ → ℝ) :
    Set (TargetYAt m nu × TargetYAt m nu) :=
  {uw | ∃ v : TargetYAt m nu, TimeWeakDerivativeAt m nu uw.1 v ∧
    ∀ᵐ t : ℝ ∂(volume : Measure ℝ),
      ∃ hu : uw.1 t ∈ (RetainedCutoffMinimalAt m hm nu hnu z₀ lambda chi t).domain,
        RetainedCutoffMinimalAt m hm nu hnu z₀ lambda chi t ⟨uw.1 t, hu⟩ =
          uw.2 t + v t + WeightDerivative epsilon h t • uw.1 t}

/-- Fixed-cone adjoint-identification goal; this definition supplies no proof. -/
def WeightedAdjointIdentificationAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ)
    (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (chi h : ℝ → ℝ) (epsilon : ℝ),
    CutoffConditions chi → WeightProfile h → 0 < epsilon →
      WeightedAdjointGraphAt m hm nu hnu z₀ lambda chi epsilon h =
        WeightedFormalAdjointGraphAt m hm nu hnu z₀ lambda chi epsilon h

/-- Kernel minus ordinary adjoint kernel of the actual partial map.
Its Fredholm interpretation requires the output conditions below. -/
def PartialMapIndexAt (m nu : ℕ)
    (P : LinearPMap (RingHom.id ℝ) (TargetYAt m nu) (TargetYAt m nu)) : ℤ :=
  (Module.finrank ℝ P.toFun.ker : ℤ) - (Module.finrank ℝ P.adjoint.toFun.ker : ℤ)

/-- Exact-graph closed densely defined Fredholm realization as an OUTPUT
predicate on a partial map in the actual carrier. No conclusion is an input field. -/
def RealizesWeightedFredholmAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ)
    (hnu : 0 < (nu : ℝ)) (z₀ : Circle) (lambda : birthTargetResidueInterval m)
    (chi h : ℝ → ℝ) (epsilon : ℝ)
    (P : LinearPMap (RingHom.id ℝ) (TargetYAt m nu) (TargetYAt m nu)) : Prop :=
  (P.graph : Set (TargetYAt m nu × TargetYAt m nu)) =
      WeightedCylinderGraphAt m hm nu hnu z₀ lambda chi epsilon h ∧
    IsClosed (P.graph : Set (TargetYAt m nu × TargetYAt m nu)) ∧
    Dense (P.domain : Set (TargetYAt m nu)) ∧ IsClosed (Set.range P) ∧
    FiniteDimensional ℝ P.toFun.ker ∧ FiniteDimensional ℝ P.adjoint.toFun.ker

/-- Fixed-cone first-order output goal on the strict birth chamber. It includes
existence of a positive small-weight interval and of a genuine realization for
every weight in that interval. This is not an assertion for all positive cones,
a uniform chamber transport theorem, or an identification with an ASD grade. -/
def FirstOrderOutputAt (m : ℕ) (hm : 2 ≤ m) (nu : ℕ) (hnu : 0 < (nu : ℝ)) : Prop :=
  ∀ (z₀ : Circle) (lambda : birthTargetResidueInterval m) (chi h : ℝ → ℝ),
    birthTargetLowerResidue m < lambda.val → CutoffConditions chi → WeightProfile h →
      ∃ epsilon₀ : ℝ, 0 < epsilon₀ ∧ ∀ epsilon : ℝ,
        0 < epsilon → epsilon < epsilon₀ →
          ∃ P : LinearPMap (RingHom.id ℝ) (TargetYAt m nu) (TargetYAt m nu),
            RealizesWeightedFredholmAt m hm nu hnu z₀ lambda chi h epsilon P ∧
            -3 ≤ PartialMapIndexAt m nu P ∧ PartialMapIndexAt m nu P ≤ 3

/-- The original selected cone specialization, without changing any path data.
Unfolding the definitions gives the fixed-m part of ActualFirstOrderIndexBound. -/
abbrev FirstOrderOutputAtOriginalCone (m : ℕ) (hm : 2 ≤ m) : Prop :=
  FirstOrderOutputAt m hm (targetConeIndex m) (targetConeIndex_pos m hm)

end KnotHolonomy.ProofContracts20261013.ConeCylinder
