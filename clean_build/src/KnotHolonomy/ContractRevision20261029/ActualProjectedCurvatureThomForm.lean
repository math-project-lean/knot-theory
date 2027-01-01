import KnotHolonomy.ContractRevision20261029.ActualThomSignedDensity

/-!
The mixed term uses the SAME actual physical ambient curvature and the
ORIGINAL normal projection.  Its projected trace is bundled as a genuine
real two-form, using the already proved native curvature two-tensor.
Wedging it with the SAME raw Thom form gives exactly the literal original
six-slot mixed coefficient.  No constancy along normal fibers is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff Bundle BigOperators
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference ASDCharacteristicNumbers
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFiber
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureTrace
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientCurvatureFourForm
open KnotHolonomy.ContractRevision20261029.ActualComplementCurvatureRestriction
open KnotHolonomy.ContractRevision20261029.ActualReferenceChernWeilCoefficients
open KnotHolonomy.ContractRevision20261029.ActualThomSignedDensity

namespace KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureThomForm
universe u
variable {K : Representative} {d : ImmersedDisk K}
    (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- The matrix of the given SAME endomorphism in the original fiber coordinates. -/
def endomorphismCoordinateMatrix (x : Ambient d)
    (P : E.AmbientFiber x →L[ℂ] E.AmbientFiber x) : Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    ((ambientFiberCoordinates E x).toLinearEquiv.conj P.toLinearMap)

/-- The true imaginary projected curvature two-form.  The endomorphism is
arbitrary here; the actual original normal projection is used below. -/
def actualProjectedCurvatureTwoForm
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) (P : E.AmbientFiber x →L[ℂ] E.AmbientFiber x) :
    letI := G.ambientCharts;
    TangentSpace (𝓡 4) x [⋀^Fin 2]→L[ℝ] ℝ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ∑ i : Fin 2, ∑ j : Fin 2,
    ((endomorphismCoordinateMatrix G E x P j i).re •
        actualAmbientCurvatureEntryTwoForm G E B hB x Complex.imCLM i j +
      (endomorphismCoordinateMatrix G E x P j i).im •
        actualAmbientCurvatureEntryTwoForm G E B hB x Complex.reCLM i j)

theorem actualProjectedCurvatureTwoForm_apply_matrix
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (x : Ambient d) (P : E.AmbientFiber x →L[ℂ] E.AmbientFiber x)
    (v w : letI := G.ambientCharts; TangentSpace (𝓡 4) x) :
    actualProjectedCurvatureTwoForm G E B hB x P ![v,w] =
      (Matrix.trace (ambientCurvatureMatrix E B x v w *
        endomorphismCoordinateMatrix G E x P)).im := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  simp only [actualProjectedCurvatureTwoForm, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    actualAmbientCurvatureEntryTwoForm_apply, Complex.imCLM_apply, Complex.reCLM_apply,
    smul_eq_mul]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.mul_im,
    Fin.sum_univ_succ] <;> ring

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
variable (e : letI := G.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model E.AmbientFiber → Ambient d))
variable [e.IsLinear ℂ] [MemTrivializationAtlas e]

/-- Exact intrinsic trace; the chosen fiber coordinates disappear. -/
theorem actualProjectedCurvatureTwoForm_apply_trace
    (B : AmbientConnection E)
    (hB : letI := G.ambientCharts; letI := G.ambientManifold;
      CovariantDerivative.ContMDiffCovariantDerivative B ∞)
    (hSU2 : AmbientSU2Condition E B)
    (x : Ambient d) (hx : x ∈ e.baseSet)
    (P : E.AmbientFiber x →L[ℂ] E.AmbientFiber x)
    (v w : letI := G.ambientCharts; TangentSpace (𝓡 4) x) :
    actualProjectedCurvatureTwoForm G E B hB x P ![v,w] =
      (LinearMap.trace ℂ (E.AmbientFiber x)
        ((actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hx v w).toLinearMap.comp
          P.toLinearMap)).im := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  rw [actualProjectedCurvatureTwoForm_apply_matrix,
    actualAmbientCurvatureMatrix_toMatrix G E e B hB hSU2 x hx v w]
  apply congrArg Complex.im
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
  let c := (ambientFiberCoordinates E x).toLinearEquiv
  let F := (actualAmbientPhysicalCurvatureEndomorphism G E e B hB hSU2 x hx v w).toLinearMap
  change Matrix.trace (LinearMap.toMatrix b b (c.conj F) *
    LinearMap.toMatrix b b (c.conj P.toLinearMap)) = _
  rw [← LinearMap.toMatrix_comp b b b (c.conj F) (c.conj P.toLinearMap),
    ← c.conj_comp P.toLinearMap F, ← LinearMap.trace_eq_matrix_trace ℂ b]
  exact LinearMap.trace_conj' _ _

section Original
variable {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

/-- Pullback of the actual projected curvature by the literal complement inclusion. -/
def actualComplementProjectedCurvatureTwoForm
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∈ S.normalReduction.neighborhood) :
    TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (actualProjectedCurvatureTwoForm S.completion S.bundle S.ambientReference
    hS.ambient_smooth q.val (S.normalReduction.projection ⟨q.val,hq⟩)).compContinuousLinearMap
      (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement S.completion → Ambient d) q)

local instance originalAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model S.bundle.AmbientFiber) := by
  letI := S.completion.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := S.bundle.AmbientFiber)
variable (eS : letI := S.completion.ambientCharts;
  Trivialization SU2Model (TotalSpace.proj : TotalSpace SU2Model S.bundle.AmbientFiber → Ambient d))
variable [eS.IsLinear ℂ] [MemTrivializationAtlas eS]

theorem actualComplementProjectedCurvatureTwoForm_pair
    (q : ASDGeometry.Complement S.completion) (he : q.val ∈ eS.baseSet)
    (hq : q.val ∈ S.normalReduction.neighborhood) (v w : TangentSpace (𝓡 4) q) :
    actualComplementProjectedCurvatureTwoForm S hS q hq ![v,w] =
      (LinearMap.trace ℂ (S.bundle.Fiber q)
        ((physicalReferenceEndomorphism S hS eS q he v w).toLinearMap.comp
          (S.normalReduction.projection ⟨q.val,hq⟩).toLinearMap)).im := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  simp only [actualComplementProjectedCurvatureTwoForm,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, realLinearMap_pair]
  exact actualProjectedCurvatureTwoForm_apply_trace S.completion S.bundle eS
    S.ambientReference hS.ambient_smooth hS.ambient_su2 q.val he
    (S.normalReduction.projection ⟨q.val,hq⟩) _ _
end Original
end KnotHolonomy.ContractRevision20261029.ActualProjectedCurvatureThomForm
end
