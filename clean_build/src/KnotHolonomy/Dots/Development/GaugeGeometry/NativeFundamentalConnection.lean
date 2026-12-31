import KnotHolonomy.Dots.Development.GaugeGeometry.NativeRegularity
import KnotHolonomy.Dots.Development.FlatCorrespondence.FundamentalBundle

/-!
# The faithful defining native connection of the original canonical matrix form

The fiber is the already existing FundamentalFiber = Fin 2 → ℂ, with its unchanged
norm and full SU2 action. The native connection is dψ+Aψ on the specified trivial
bundle. No representation-derived bundle triviality or parallel-frame existence
is assumed or claimed.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.FlatCorrespondence
namespace KnotHolonomy.Dots.Development.GaugeGeometry

/-- Literal matrix multiplication on the existing faithful defining fiber,
bundled continuously in the original finite-dimensional norms. -/
def matrixFundamentalAction : Matrix2 →L[ℝ] FundamentalFiber →L[ℝ] FundamentalFiber :=
  LinearMap.toContinuousLinearMap {
    toFun A := ((A.mulVecLin).restrictScalars ℝ).toContinuousLinearMap
    map_add' A B := by
      apply ContinuousLinearMap.ext
      intro v
      exact Matrix.add_mulVec A B v
    map_smul' r A := by
      apply ContinuousLinearMap.ext
      intro v
      exact Matrix.smul_mulVec r A v }

@[simp] theorem matrixFundamentalAction_apply (A : Matrix2) (v : FundamentalFiber) :
    matrixFundamentalAction A v = A *ᵥ v := rfl

/-- On the original SU2 group, this is exactly the already constructed
faithful action, including its action on the finite center. -/
theorem matrixFundamentalAction_su2 (U : SU2) :
    matrixFundamentalAction (U : Matrix2) = fundamentalAction U := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The actual lower-order coefficient inserted into the native defining
connection. It uses only the one canonical tangent matrix form. -/
def fundamentalOneForm (A : TangentMatrixForm I (M := M)) (p : M) :
    FundamentalFiber →L[ℝ] TangentSpace I p →L[ℝ] FundamentalFiber :=
  LinearMap.toContinuousLinearMap {
    toFun v := (matrixFundamentalAction.flip v).comp (A p)
    map_add' v w := by
      apply ContinuousLinearMap.ext
      intro u
      exact map_add (matrixFundamentalAction (A p u)) v w
    map_smul' r v := by
      apply ContinuousLinearMap.ext
      intro u
      exact map_smul (matrixFundamentalAction (A p u)) r v }

@[simp] theorem fundamentalOneForm_apply (A : TangentMatrixForm I (M := M))
    (p : M) (v : FundamentalFiber) (u : TangentSpace I p) :
    fundamentalOneForm I A p v u = A p u *ᵥ v := rfl

/-- The original matrix form defines a genuine native faithful defining
connection by Mathlib addOneForm, whose native laws are proved by construction. -/
def nativeFundamentalConnection (A : TangentMatrixForm I (M := M)) :
    CovariantDerivative I FundamentalFiber (Bundle.Trivial M FundamentalFiber) :=
  (trivialNativeCovariantDerivative I FundamentalFiber).addOneForm (fundamentalOneForm I A)

/-- Its actual native action is exactly dψ+Aψ. This displayed formula alone
asserts no differentiability of arbitrary totalized sections. -/
theorem nativeFundamentalConnection_apply (A : TangentMatrixForm I (M := M))
    (ψ : M → FundamentalFiber) (p : M) (u : TangentSpace I p) :
    nativeFundamentalConnection I A ψ p u = mvfderiv I ψ p u + A p u *ᵥ ψ p := by
  simp only [nativeFundamentalConnection, CovariantDerivative.addOneForm,
    add_apply, trivialNativeCovariantDerivative_apply, fundamentalOneForm_apply]

variable [IsManifold I ∞ M]

/-- Actual smooth matrix tangent evaluation and an actual smooth defining
section give genuine smooth tangent evaluation of the native derivative. -/
theorem nativeFundamentalConnection_evaluation_contMDiff
    (A : TangentMatrixForm I (M := M))
    (hA : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2))
    (ψ : M → FundamentalFiber) (hψ : ContMDiff I 𝓘(ℝ, FundamentalFiber) ∞ ψ) :
    ContMDiff I.tangent 𝓘(ℝ, FundamentalFiber) ∞
      (fun z : TangentBundle I M => nativeFundamentalConnection I A ψ z.proj z.2) := by
  have hp : ContMDiff I.tangent I ∞ (fun z : TangentBundle I M => z.proj) :=
    Bundle.contMDiff_proj (TangentSpace I)
  have hm := (matrixFundamentalAction.contDiff.comp_contMDiff hA).clm_apply (hψ.comp hp)
  have hd := mvfderiv_evaluation_contMDiff I ψ hψ
  convert hd.add hm using 1
  funext z
  exact nativeFundamentalConnection_apply I A ψ z.proj z.2

/-- The original faithful defining connection has the genuine separate native
C∞ predicate, derived from its supplied actual coefficient regularity. -/
theorem nativeFundamentalConnection_contMDiff [FiniteDimensional ℝ E]
    (A : TangentMatrixForm I (M := M))
    (hA : ContMDiff I.tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle I M => A z.proj z.2)) :
    CovariantDerivative.ContMDiffCovariantDerivative (nativeFundamentalConnection I A) ∞ := by
  refine ⟨⟨?_⟩⟩
  intro ψ hψ
  have hs : ContMDiff I (I.prod 𝓘(ℝ, FundamentalFiber)) ∞
      (fun p => (⟨p, ψ p⟩ : TotalSpace FundamentalFiber (Bundle.Trivial M FundamentalFiber))) :=
    contMDiffOn_univ.mp (by simpa using hψ)
  have hv := (contMDiff_trivial_section_iff I FundamentalFiber ψ).mp hs
  exact (tangentForm_section_contMDiff_of_evaluation I _
    (nativeFundamentalConnection_evaluation_contMDiff I A hA ψ hv)).contMDiffOn

end KnotHolonomy.Dots.Development.GaugeGeometry
