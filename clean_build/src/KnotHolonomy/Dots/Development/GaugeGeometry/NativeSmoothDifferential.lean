import KnotHolonomy.Dots.Development.GaugeGeometry.NativeExteriorLinearity
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Native real-linear differentials on existing smooth section spaces

The domain carriers are Mathlib ContMDiffSection of the original vector bundle
and Hom(TM,V). Their actual smoothness proves every differentiation hypothesis.
The target of D1 is the literal alternating tangent-bilinear family, not a new
closedness carrier. No linearity on arbitrary totalized sections is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set NormedSpace FiberBundle
open scoped Manifold ContDiff
namespace KnotHolonomy.Dots.Development.GaugeGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
  [∀ p, TopologicalSpace (V p)] [∀ p, IsTopologicalAddGroup (V p)]
  [∀ p, ContinuousSMul ℝ (V p)] [FiberBundle F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- A native smooth Hom(TM,V) section has genuine smooth tangent evaluation
into the original bundle total space. No coordinate surrogate is inserted. -/
theorem nativeSmoothOneForm_evaluation_contMDiff
    (α : ContMDiffSection I (E →L[ℝ] F) ∞
      (fun p : M => TangentSpace I p →L[ℝ] V p)) :
    ContMDiff I.tangent (I.prod 𝓘(ℝ, F)) ∞
      (fun z : TangentBundle I M => (⟨z.proj, α z.proj z.2⟩ : TotalSpace F V)) := by
  have hp : ContMDiff I.tangent I ∞ (fun z : TangentBundle I M => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace I)
  exact (α.contMDiff.comp hp).clm_bundle_apply contMDiff_id

/-- The actual native connection is a genuine real-linear map on the existing
smooth-section carrier when its native C∞ regularity predicate is proved. -/
def nativeSmoothD0 (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    ContMDiffSection I F ∞ V →ₗ[ℝ]
      ContMDiffSection I (E →L[ℝ] F) ∞ (fun p : M => TangentSpace I p →L[ℝ] V p) where
  toFun σ := ⟨cov σ, by
    apply contMDiffOn_univ.mp
    exact hcov.contMDiff.contMDiff (by simpa using σ.contMDiff.contMDiffOn)⟩
  map_add' σ τ := by
    apply ContMDiffSection.ext
    intro p
    exact cov.isCovariantDerivativeOnUniv.add σ.mdifferentiableAt τ.mdifferentiableAt
  map_smul' r σ := by
    apply ContMDiffSection.ext
    intro p
    have h := cov.isCovariantDerivativeOnUniv.leibniz (x := p) σ.mdifferentiableAt
      (mdifferentiableAt_const (c := r))
    simp only [mvfderiv_const, ContinuousLinearMap.zero_smulRight, add_zero] at h
    convert h using 1

@[simp] theorem nativeSmoothD0_apply (cov : CovariantDerivative I F V)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (σ : ContMDiffSection I F ∞ V) (p : M) :
    nativeSmoothD0 cov hcov σ p = cov σ p := rfl

variable [CompleteSpace E] [FiniteDimensional ℝ E]

/-- The genuine native covariant exterior derivative is real linear on the
existing smooth Hom(TM,V) section carrier, with regularity proved from that carrier. -/
def nativeSmoothD1 (cov : CovariantDerivative I F V) :
    ContMDiffSection I (E →L[ℝ] F) ∞ (fun p : M => TangentSpace I p →L[ℝ] V p) →ₗ[ℝ]
      ((p : M) → TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] V p) where
  toFun α := nativeCovariantExteriorDerivative cov α
    ((nativeSmoothOneForm_evaluation_contMDiff α).mdifferentiable (by simp))
  map_add' α β := by
    exact nativeCovariantExteriorDerivative_add cov α β _ _ _
  map_smul' r α := by
    exact nativeCovariantExteriorDerivative_const_smul cov r α _ _

/-- The linear map is literally the previously constructed native exterior
operation, including its genuinely derived tangent-evaluation regularity. -/
theorem nativeSmoothD1_apply (cov : CovariantDerivative I F V)
    (α : ContMDiffSection I (E →L[ℝ] F) ∞ (fun p : M => TangentSpace I p →L[ℝ] V p)) :
    nativeSmoothD1 cov α = nativeCovariantExteriorDerivative cov α
      ((nativeSmoothOneForm_evaluation_contMDiff α).mdifferentiable (by simp)) := rfl

@[simp] theorem nativeSmoothD1_self (cov : CovariantDerivative I F V)
    (α : ContMDiffSection I (E →L[ℝ] F) ∞ (fun p : M => TangentSpace I p →L[ℝ] V p))
    (p : M) (u : TangentSpace I p) : nativeSmoothD1 cov α p u u = 0 :=
  nativeCovariantExteriorDerivative_self cov α
    ((nativeSmoothOneForm_evaluation_contMDiff α).mdifferentiable (by simp)) p u

theorem nativeSmoothD1_antisymm (cov : CovariantDerivative I F V)
    (α : ContMDiffSection I (E →L[ℝ] F) ∞ (fun p : M => TangentSpace I p →L[ℝ] V p))
    (p : M) (u w : TangentSpace I p) :
    nativeSmoothD1 cov α p u w = -nativeSmoothD1 cov α p w u :=
  nativeCovariantExteriorDerivative_antisymm cov α
    ((nativeSmoothOneForm_evaluation_contMDiff α).mdifferentiable (by simp)) p u w

end KnotHolonomy.Dots.Development.GaugeGeometry
