import KnotHolonomy.Dots.Development.GaugeGeometry.NativeSmoothDifferential
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldNativeGauge

/-!
# Genuine SU2 gauge actions on the native smooth trivial-adjoint carriers

The gauge parameter is the original SU2-valued map. The action reuses the exact
adjointLinear matrix conjugation and existing native smooth-section carriers.
No global triviality of a representation-derived bundle or faithful Ad action
is asserted. No new norm is placed on actual su2 or on smooth sections.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold NormedSpace
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Actual smooth SU2 conjugation on the unchanged native smooth zero-form carrier. -/
def nativeSmoothGauge0 (g : M → SU2)
    (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2))) :
    ContMDiffSection I su2 ∞ (Bundle.Trivial M su2) →ₗ[ℝ]
      ContMDiffSection I su2 ∞ (Bundle.Trivial M su2) where
  toFun σ := ⟨fun p => adjointLinear (g p) (σ p), by
    apply (contMDiff_trivial_section_iff I su2 _).mpr
    exact adjointLinear_contMDiff I g σ hg
      ((contMDiff_trivial_section_iff I su2 σ).mp σ.contMDiff)⟩
  map_add' σ τ := by
    apply ContMDiffSection.ext
    intro p
    exact map_add (adjointLinear (g p)) (σ p) (τ p)
  map_smul' r σ := by
    apply ContMDiffSection.ext
    intro p
    exact map_smul (adjointLinear (g p)) r (σ p)

@[simp] theorem nativeSmoothGauge0_apply (g : M → SU2)
    (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2)))
    (σ : ContMDiffSection I su2 ∞ (Bundle.Trivial M su2)) (p : M) :
    nativeSmoothGauge0 I g hg σ p = adjointLinear (g p) (σ p) := rfl

/-- Actual native smooth su2 one-form evaluation is smooth in the original
su2 norm; this is the fiber component of the genuine total-space evaluation. -/
theorem nativeSmoothSU2OneForm_evaluation_contMDiff
    (α : ContMDiffSection I (E →L[ℝ] su2) ∞ (fun p : M => TangentSpace I p →L[ℝ] su2)) :
    ContMDiff I.tangent 𝓘(ℝ, su2) ∞ (fun z : TangentBundle I M => α z.proj z.2) := by
  intro z
  exact (Bundle.contMDiffAt_totalSpace.mp (nativeSmoothOneForm_evaluation_contMDiff α z)).2

/-- Actual smooth SU2 conjugation of native one-forms. The pointwise bounded
map is the existing adjointLinear made continuous in the same finite-dimensional su2 norm. -/
def nativeSmoothGauge1 (g : M → SU2)
    (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2))) :
    ContMDiffSection I (E →L[ℝ] su2) ∞ (fun p : M => TangentSpace I p →L[ℝ] su2) →ₗ[ℝ]
      ContMDiffSection I (E →L[ℝ] su2) ∞ (fun p : M => TangentSpace I p →L[ℝ] su2) where
  toFun α := ⟨fun p => (LinearMap.toContinuousLinearMap (adjointLinear (g p))).comp (α p), by
    apply tangentForm_section_contMDiff_of_evaluation I
    exact adjointLinear_contMDiff I.tangent (fun z : TangentBundle I M => g z.proj)
      (fun z => α z.proj z.2) (hg.comp (Bundle.contMDiff_proj (TangentSpace I)))
      (nativeSmoothSU2OneForm_evaluation_contMDiff I α)⟩
  map_add' α β := by
    apply ContMDiffSection.ext
    intro p
    apply ContinuousLinearMap.ext
    intro u
    exact map_add (adjointLinear (g p)) (α p u) (β p u)
  map_smul' r α := by
    apply ContMDiffSection.ext
    intro p
    apply ContinuousLinearMap.ext
    intro u
    exact map_smul (adjointLinear (g p)) r (α p u)

@[simp] theorem nativeSmoothGauge1_apply (g : M → SU2)
    (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2)))
    (α : ContMDiffSection I (E →L[ℝ] su2) ∞ (fun p : M => TangentSpace I p →L[ℝ] su2))
    (p : M) (u : TangentSpace I p) :
    nativeSmoothGauge1 I g hg α p u = adjointLinear (g p) (α p u) := rfl

/-- The original identity SU2 gauge acts identically on the native zero-form carrier. -/
theorem nativeSmoothGauge0_one : nativeSmoothGauge0 I (fun _ : M => (1 : SU2)) contMDiff_const = LinearMap.id := by
  apply LinearMap.ext
  intro σ
  apply ContMDiffSection.ext
  intro p
  simp

/-- The original identity SU2 gauge acts identically on the native one-form carrier. -/
theorem nativeSmoothGauge1_one : nativeSmoothGauge1 I (fun _ : M => (1 : SU2)) contMDiff_const = LinearMap.id := by
  apply LinearMap.ext
  intro α
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro u
  simp

/-- Inverse actual SU2 gauges undo the zero-form action, without assuming
faithfulness of the adjoint representation. -/
theorem nativeSmoothGauge0_inv_comp (g : M → SU2)
    (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2))) :
    (nativeSmoothGauge0 I (fun p => (g p)⁻¹) (su2Inverse_contMDiff I g hg)).comp
      (nativeSmoothGauge0 I g hg) = LinearMap.id := by
  apply LinearMap.ext
  intro σ
  apply ContMDiffSection.ext
  intro p
  change (adjointLinear (g p)⁻¹ * adjointLinear (g p)) (σ p) = σ p
  rw [← adjointLinear_mul, inv_mul_cancel, adjointLinear_one]
  rfl

/-- Inverse actual SU2 gauges undo the one-form action on the same smooth
Hom(TM,su2) carrier. No operator-norm isometry is asserted. -/
theorem nativeSmoothGauge1_inv_comp (g : M → SU2)
    (hg : ContMDiff I 𝓘(ℝ, Matrix2) ∞ (fun p => (g p : Matrix2))) :
    (nativeSmoothGauge1 I (fun p => (g p)⁻¹) (su2Inverse_contMDiff I g hg)).comp
      (nativeSmoothGauge1 I g hg) = LinearMap.id := by
  apply LinearMap.ext
  intro α
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro u
  change (adjointLinear (g p)⁻¹ * adjointLinear (g p)) (α p u) = α p u
  rw [← adjointLinear_mul, inv_mul_cancel, adjointLinear_one]
  rfl

end KnotHolonomy.Dots.Development.GaugeGeometry
