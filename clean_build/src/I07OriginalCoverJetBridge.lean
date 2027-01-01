import I07NativeCovariantCoefficients
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverCovariantTensor

/-!
The original full normal-cover reference derivative and the native finite-jet
packaging compute the same primitive first-order expression. The original
cover metric, reference coefficient, and Christoffel values are used
literally. No replacement atlas or equality of original and I06 charts is
introduced. The missing same-I06 geometric calibration is separate.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalCoverJetBridge
open NativeFiniteJets I07NativeCovariantCoefficients
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeModelTensorCoefficients NativeModelCovariantTensor
open NativeModelCovariantAlgebra NativeNormalCoverCovariantTensor

universe v
variable {n p : ℕ} {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The native finite jet with both primitive geometric coefficients exposed. -/
def rawJet (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (Γ : Model n → Model n →L[ℝ] Model n →L[ℝ] Model n)
    (T : Model n → NativeOrdered n p W) (x : Model n) : NativeOrdered n (p+1) W :=
  orderedDerivativeTensor T x +
    ((((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
      (fun _ : Fin p => Model n) W W).flip (T x)).comp (B x)).uncurryLeft) -
    (((T x).fderivCompContinuousLinearMap (fun _ => ContinuousLinearMap.id ℝ (Model n))).comp
      (ContinuousLinearMap.pi (fun _ : Fin p => Γ x))).uncurryLeft

theorem rawJet_apply (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (Γ : Model n → Model n →L[ℝ] Model n →L[ℝ] Model n)
    (T : Model n → NativeOrdered n p W) (x : Model n) (v : Fin (p+1) → Model n) :
    rawJet B Γ T x v = fderiv ℝ T x (v 0) (Fin.tail v) +
      B x (v 0) (T x (Fin.tail v)) -
      ∑ a : Fin p, T x (Function.update (Fin.tail v) a (Γ x (v 0) (v a.succ))) := by
  change fderiv ℝ T x (v 0) (Fin.tail v) + B x (v 0) (T x (Fin.tail v)) -
    ((T x).fderivCompContinuousLinearMap (fun _ => ContinuousLinearMap.id ℝ (Model n))
      (fun _ => Γ x (v 0))) (Fin.tail v) = _
  rw [ContinuousMultilinearMap.fderivCompContinuousLinearMap_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  funext k
  by_cases hk : k = a
  · subst k
    simp
    rfl
  · simp [Function.update, hk]

/-- Actual native coefficients are exposed without any assumed operator identity. -/
theorem nativeCovariantTensor_eq_rawJet
    {M : Type*} [TopologicalSpace M] {A : NativeAtlasData M}
    {V : A.Chart → Type*} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℝ (V i)] (C : LocalConnectionCoefficients A V)
    (i : A.Chart) (T : A.Model → NativeOrdered A.dimension p (V i)) (x : A.Model) :
    orderedCovariantTensor C i T x = rawJet (C.coefficient i) (C.christoffel i) T x := rfl

/-- Bilinear packaging of the literal original Christoffel values on its
actual coordinate basis. This is a finite reconstruction, not new data. -/
def originalModelGamma (g : SmoothMetric (n := n) (Model n)) (x : Model n) :
    Model n →L[ℝ] Model n →L[ℝ] Model n :=
  ∑ a : Fin n, (coordinateCovector a).smulRight
    (∑ b : Fin n, (coordinateCovector b).smulRight
      (nativeChartChristoffelVector g (0 : Model n) x
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b)))

theorem originalModelGamma_basis (g : SmoothMetric (n := n) (Model n)) (x : Model n)
    (a b : Fin n) :
    originalModelGamma g x (EuclideanSpace.basisFun (Fin n) ℝ a)
        (EuclideanSpace.basisFun (Fin n) ℝ b) =
      nativeChartChristoffelVector g (0 : Model n) x
        (EuclideanSpace.basisFun (Fin n) ℝ a) (EuclideanSpace.basisFun (Fin n) ℝ b) := by
  classical
  simp [originalModelGamma, EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Equality is proved by actual tensor coefficient reconstruction. -/
theorem originalModelCovariantTensor_eq_rawJet
    (g : SmoothMetric (n := n) (Model n))
    (B : Model n → Model n →L[ℝ] W →L[ℝ] W)
    (T : Model n → NativeOrdered n p W) (x : Model n) :
    actualModelCovariantTensor g B T x = rawJet B (originalModelGamma g) T x := by
  apply actualModelTensor_ext_basis
  intro index
  rw [actualModelCovariantTensor_basis_geometric, rawJet_apply]
  simp only [originalModelGamma_basis]
  rfl

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeNormalCoverLeviCivita NativeCoverCoefficientCurvature

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)

/-- Literal original full-cover metric and reference coefficient, including
the axis in their definition. No ordinary/end chart replaces this cover. -/
theorem actualReferenceCoverCovariantTensor_eq_rawJet
    (s : Completion.Surface disk)
    (T : Model 4 → NativeOrdered 4 p AdjointModel) (x : Model 4) :
    actualReferenceCoverCovariantTensor S hS s T x =
      rawJet (referenceCoverCoefficients S hS s)
        (originalModelGamma (actualAtlasCoverSmoothMetric S hS s)) T x :=
  originalModelCovariantTensor_eq_rawJet
    (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s) T x

end KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalCoverJetBridge

open KnotHolonomy.ContractRevision20261117.SourceForward0306.I07OriginalCoverJetBridge
#print axioms nativeCovariantTensor_eq_rawJet
#print axioms originalModelGamma_basis
#print axioms originalModelCovariantTensor_eq_rawJet
#print axioms actualReferenceCoverCovariantTensor_eq_rawJet
