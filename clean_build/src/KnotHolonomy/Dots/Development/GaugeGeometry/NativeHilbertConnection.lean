import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldMatrixCalculus
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeConcrete
import KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertBracket

/-!
# Native connection in the separately tagged trace-Hilbert realization

The existing actual su2 norm and native connection are unchanged. The tagged
Hilbert coefficient space and its exact CLE are the previously proved ones.
The native connection here is built by the same actual tangent form and the
transported existing adjoint one-form. Derivative intertwining retains actual
section differentiability. No differential adjoint domain is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise InnerProductSpace
open Bundle Manifold Function
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ V H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A bounded coefficient map commutes with the actual manifold derivative
of an actually differentiable section. -/
theorem clm_mvfderiv_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {σ : M → F} {p : M}
    (hσ : MDifferentiableAt I 𝓘(ℝ, F) σ p) :
    mvfderiv I (fun q => L (σ q)) p = L.comp (mvfderiv I σ p) := by
  have hL : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, G) L (σ p) :=
    L.differentiableAt.mdifferentiableAt
  change mvfderiv I (L ∘ σ) p = _
  rw [mvfderiv_comp p hL hσ, mvfderiv_eq_fderiv, L.fderiv]
  rfl

/-- The previously constructed actual adjoint one-form transported through
the fixed Hilbert-to-actual CLE, in Mathlib's native endomorphism-form order. -/
def hilbertAdjointOneForm (A : TangentMatrixForm I (M := M))
    (hA : ∀ p u, A p u ∈ su2) (p : M) :
    HilbertSU2 →L[ℝ] (TangentSpace I p →L[ℝ] HilbertSU2) :=
  LinearMap.toContinuousLinearMap {
    toFun X := toActual.symm.toContinuousLinearMap.comp (su2AdjointOneForm I A hA p (toActual X))
    map_add' := by
      intro X Y
      simp only [map_add, ContinuousLinearMap.comp_add]
    map_smul' := by
      intro r X
      simp only [map_smul, ContinuousLinearMap.comp_smul, RingHom.id_apply] }

@[simp] theorem hilbertAdjointOneForm_apply (A : TangentMatrixForm I (M := M))
    (hA : ∀ p u, A p u ∈ su2) (p : M) (X : HilbertSU2) (u : TangentSpace I p) :
    hilbertAdjointOneForm I A hA p X u =
      adjoint (tangentFormToSU2 I A hA p u) X := by
  change toActual.symm (su2AdjointOneForm I A hA p (toActual X) u) = _
  rw [su2AdjointOneForm_apply]
  rfl

/-- A genuine native connection on the fixed tagged Hilbert trivial bundle.
The actual max-norm su2 connection is neither redefined nor renormed. -/
def hilbertNativeAdjointConnection (A : TangentMatrixForm I (M := M))
    (hA : ∀ p u, A p u ∈ su2) :
    CovariantDerivative I HilbertSU2 (Bundle.Trivial M HilbertSU2) :=
  (trivialNativeCovariantDerivative I HilbertSU2).addOneForm (hilbertAdjointOneForm I A hA)

/-- Actual derivative plus the already proved bounded Hilbert adjoint action. -/
theorem hilbertNativeAdjointConnection_apply (A : TangentMatrixForm I (M := M))
    (hA : ∀ p u, A p u ∈ su2) (σ : M → HilbertSU2) (p : M) (u : TangentSpace I p) :
    hilbertNativeAdjointConnection I A hA σ p u =
      mvfderiv I σ p u + adjoint (tangentFormToSU2 I A hA p u) (σ p) := by
  simp only [hilbertNativeAdjointConnection, CovariantDerivative.addOneForm, add_apply,
    trivialNativeCovariantDerivative_apply, hilbertAdjointOneForm_apply]

/-- Exact intertwining with the unchanged actual-su2 native connection,
for an actually differentiable tagged section. -/
theorem hilbertNativeAdjointConnection_toActual (A : TangentMatrixForm I (M := M))
    (hA : ∀ p u, A p u ∈ su2) (σ : M → HilbertSU2) (p : M) (u : TangentSpace I p)
    (hσ : MDifferentiableAt I 𝓘(ℝ, HilbertSU2) σ p) :
    toActual (hilbertNativeAdjointConnection I A hA σ p u) =
      nativeAdjointConnection I A hA (fun q => toActual (σ q)) p u := by
  have hd := clm_mvfderiv_comp I toActual.toContinuousLinearMap hσ
  change mvfderiv I (fun q => toActual (σ q)) p =
    toActual.toContinuousLinearMap.comp (mvfderiv I σ p) at hd
  rw [hilbertNativeAdjointConnection_apply, map_add, nativeAdjointConnection_apply, hd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    adjoint_apply, toActual.apply_symm_apply]

/-- The inverse CLE intertwines the original actual-su2 connection with
its tagged Hilbert realization, under actual section differentiability. -/
theorem hilbertNativeAdjointConnection_fromActual (A : TangentMatrixForm I (M := M))
    (hA : ∀ p u, A p u ∈ su2) (σ : M → su2) (p : M) (u : TangentSpace I p)
    (hσ : MDifferentiableAt I 𝓘(ℝ, su2) σ p) :
    hilbertNativeAdjointConnection I A hA (fun q => toActual.symm (σ q)) p u =
      toActual.symm (nativeAdjointConnection I A hA σ p u) := by
  have hd := clm_mvfderiv_comp I toActual.symm.toContinuousLinearMap hσ
  change mvfderiv I (fun q => toActual.symm (σ q)) p =
    toActual.symm.toContinuousLinearMap.comp (mvfderiv I σ p) at hd
  rw [hilbertNativeAdjointConnection_apply, nativeAdjointConnection_apply, map_add, hd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    adjoint_apply, toActual.apply_symm_apply]

/-- The exact previously proved coefficient bound controls the native
zeroth-order connection term pointwise. No global coefficient bound is assumed. -/
theorem hilbertNativeAdjointConnection_lowerOrder_bound
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (σ : M → HilbertSU2) (p : M) (u : TangentSpace I p) :
    ‖hilbertNativeAdjointConnection I A hA σ p u - mvfderiv I σ p u‖ ≤
      (2 * Real.sqrt 2 * ‖A p u‖) * ‖σ p‖ := by
  rw [hilbertNativeAdjointConnection_apply, add_sub_cancel_left]
  exact le_trans ((adjoint (tangentFormToSU2 I A hA p u)).le_opNorm (σ p))
    (mul_le_mul_of_nonneg_right (norm_adjoint_le_actual _) (norm_nonneg _))

/-- Actual smooth coefficient evaluation gives smooth tagged native output
on every genuinely smooth section via the fixed CLE intertwining. -/
theorem hilbertNativeAdjointConnection_evaluation_contMDiff [IsManifold I ∞ M]
    (A : TangentMatrixForm I (M := M)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2))
    (σ : M → HilbertSU2) (hσ : ContMDiff I 𝓘(ℝ, HilbertSU2) ∞ σ) :
    ContMDiff I.tangent 𝓘(ℝ, HilbertSU2) ∞
      (fun z : TangentBundle I M => hilbertNativeAdjointConnection I A hA σ z.proj z.2) := by
  have hs := toActual.contDiff.comp_contMDiff hσ
  have h := toActual.symm.contDiff.comp_contMDiff
    (nativeAdjointConnection_evaluation_contMDiff I A hA hreg _ hs)
  convert h using 1
  funext z
  apply toActual.injective
  rw [hilbertNativeAdjointConnection_toActual I A hA σ z.proj z.2
    (hσ.mdifferentiable (by simp) z.proj)]
  simp only [Function.comp_def, toActual.apply_symm_apply]

/-- The tagged realization satisfies Mathlib's actual native C∞ connection
predicate. Its regularity is derived from the supplied actual tangent form. -/
theorem hilbertNativeAdjointConnection_contMDiff [FiniteDimensional ℝ V]
    [IsManifold I ∞ M] (A : TangentMatrixForm I (M := M))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2)) :
    CovariantDerivative.ContMDiffCovariantDerivative (hilbertNativeAdjointConnection I A hA) ∞ := by
  refine ⟨⟨?_⟩⟩
  intro σ hσ
  have ht : ContMDiff I (I.prod 𝓘(ℝ, HilbertSU2)) ∞
      (fun q => (⟨q, σ q⟩ : Bundle.TotalSpace HilbertSU2 (Bundle.Trivial M HilbertSU2))) :=
    contMDiffOn_univ.mp (by simpa using hσ)
  have hf := (contMDiff_trivial_section_iff I HilbertSU2 σ).mp ht
  exact (tangentForm_section_contMDiff_of_evaluation I _
    (hilbertNativeAdjointConnection_evaluation_contMDiff I A hA hreg σ hf)).contMDiffOn

end KnotHolonomy.Dots.Development.GaugeGeometry
