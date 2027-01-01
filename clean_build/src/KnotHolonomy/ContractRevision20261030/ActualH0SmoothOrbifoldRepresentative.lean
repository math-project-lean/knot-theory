import KnotHolonomy.ContractRevision20261030.ActualH0OrdinarySmoothRepresentative
import KnotHolonomy.ContractRevision20261030.ActualH0NormalSmoothRepresentative
import KnotHolonomy.ContractRevision20261030.ActualSmoothFiniteJetCoreAdmission

/-!
SOURCE_ONLY: no elaboration/kernel receipt exists.

The source-rank-one assembly needed for genuine smooth-forcing low
solutions and homogeneous low kernels. Local regularity remains an actual
analytic output duty: this theorem does not add it to the final contract.
It identifies one SAME H0 physical tensor which is SmoothTensor and has
the original smooth full-cover lifts with their actual deck law. Global
finite covariant jet integrability is intentionally a separate next duty;
the direct original-core constructor is imported, without a support or
maximal-domain density requirement.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261030.ActualH0SmoothOrbifoldRepresentative
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.CovariantSobolev
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261021.OriginalCanonicalCoverWeakPartials
open KnotHolonomy.ContractRevision20261029.ActualCanonicalChartLinear
open KnotHolonomy.ContractRevision20261030.ActualH0OrdinarySmoothRepresentative
open KnotHolonomy.ContractRevision20261030.ActualH0NormalSmoothRepresentative

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

/-- The final local-to-smooth assembly keeps the neighborhoods inside
each finite-order quantifier. All cover tests and the full-axis deck law
refer to the same original rank-one physical tensor and original H0 class. -/
theorem actualCanonicalH0_allFinite_exists_orbifold_smooth
    (v : OriginalTensorSobolevModule S 1 0)
    (hordinary : ∀ (q : ASDGeometry.Complement S.completion)
      (index : Fin 1 → Fin 4) (out : Fin coefficientDimension),
      ∀ x ∈ chartDomain AdjointModel (V := Fiber S.bundle) q, ∀ k : ℕ,
      ∃ Q : Set (Model 4), IsOpen Q ∧ x ∈ Q ∧
        Q ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
        nativeLocalFourierSobolev Q (actualCanonicalChartScalar S hS q 1 0 0 index out v)
          (k : ℝ))
    (hnormal : ∀ (s : Completion.Surface d) (index : Fin 1 → Fin 4)
      (out : Fin coefficientDimension),
      ∀ x ∈ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart,
      ∀ k : ℕ, ∃ Q : Set (Model 4), IsOpen Q ∧ x ∈ Q ∧
        Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart ∧
        nativeLocalFourierSobolev Q
          (canonicalCoverScalarCoefficient S hS s 1 0 v 0 index out) (k : ℝ)) :
    ∃ T : CovariantTensor S.bundle 1,
      SmoothTensor AdjointModel T ∧ OrbifoldSmoothTensor S.bundle S.atlas 1 T ∧
      PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 1 0 (fun _ => 1) v T := by
  have hO := fun q index out x hx (k : ℕ) => hordinary q index out x hx (2*k+3)
  have hN := fun s index out x hx (k : ℕ) => hnormal s index out x hx (2*k+3)
  obtain ⟨T,hT,hphysical⟩ := actualCanonicalH0_ordinary_exists_smooth S hS 1 v (by
    intro q index out x hx k
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hO q index out x hx k)
  refine ⟨T,hT,?_,hphysical⟩
  apply actualCanonicalH0_normal_smooth_implies_orbifold S hS 1 v T hT hphysical
  intro s index out x hx k
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hN s index out x hx k

#print axioms actualCanonicalH0_allFinite_exists_orbifold_smooth
end KnotHolonomy.ContractRevision20261030.ActualH0SmoothOrbifoldRepresentative
end
