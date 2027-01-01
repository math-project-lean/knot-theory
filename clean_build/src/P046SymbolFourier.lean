import P046SymbolEuclidean
import GeometryAdjointCoefficients
import PrincipalCoordinateAlgebra
import I07FourierCore
import Mathlib.Analysis.Matrix.Normed

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix Matrix.Norms.Elementwise

namespace P046.SymbolFourier
open I07FourierCore
variable {N : ℕ}

def clmMatrix (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.toEuclideanLin.symm L.toLinearMap

theorem clmMatrix_action (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin N)) : Matrix.toEuclideanLin (clmMatrix L) v = L v := by
  rw [clmMatrix, LinearEquiv.apply_symm_apply]
  rfl

theorem clmMatrix_columns (L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (j k : Fin N) : clmMatrix L j k = L (EuclideanSpace.basisFun (Fin N) ℝ k) j := by
  rw [← clmMatrix_action L]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, EuclideanSpace.basisFun_apply]

def clmMatrixCLM :
    (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →L[ℝ]
      Matrix (Fin N) (Fin N) ℝ :=
  ({ toFun := clmMatrix
     map_add' := by intro L K; simp [clmMatrix]
     map_smul' := by intro r L; simp [clmMatrix] } :
    (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) →ₗ[ℝ]
      Matrix (Fin N) (Fin N) ℝ).toContinuousLinearMap

theorem clmMatrix_comp (L K : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
    clmMatrix (L.comp K) = clmMatrix L * clmMatrix K := by
  exact Matrix.toLpLin_symm_comp 2 2 2 L.toLinearMap K.toLinearMap

theorem clmMatrix_id : clmMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) = 1 :=
  Matrix.toLpLin_symm_id 2

def complexifyCLM : Matrix (Fin N) (Fin N) ℝ →L[ℝ] Mat N :=
  ({ toFun := complexifyMatrix
     map_add' := by intro A B; ext j k; simp [complexifyMatrix]
     map_smul' := by intro r A; ext j k; simp [complexifyMatrix, Complex.real_smul] } :
    Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] Mat N).toContinuousLinearMap

theorem complexify_mul (A B : Matrix (Fin N) (Fin N) ℝ) :
    complexifyMatrix (A*B) = complexifyMatrix A * complexifyMatrix B := by
  ext j k
  simp [complexifyMatrix, Matrix.mul_apply, Complex.ofReal_sum]

theorem complexify_one : complexifyMatrix (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  ext j k
  by_cases h : j = k <;> simp [complexifyMatrix, Matrix.one_apply, h]

theorem complexify_real_smul (r : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) :
    complexifyMatrix (r • A) = (r : ℂ) • complexifyMatrix A := by
  ext j k
  simp [complexifyMatrix]

def fourierFactor : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I

theorem fourierFactor_ne_zero : fourierFactor ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
  · exact Complex.I_ne_zero

end P046.SymbolFourier

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open ASDNormalConventions ASDCharacteristicNumbers
open P026OriginalContext GG28Construction P030ExactHodge NativeFiniteJets
open P038Geometry P038Commutator P046.SymbolMatrix P046.SymbolFourier I07FourierCore

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (anchor : Circle) (hn : 0 < n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : T2Space (ActualTwoCapAttachment x d S.completion) :=
  actualTwoCapAttachment_t2Space x d S.completion
variable (Q : C0 x d n S hn anchor)
  (hReduction : ReductionEndCondition S.bundle S.normalReduction)
local notation "P" => P026Original.ofOriginal x d n S hS hAb pos anchor hn Q hReduction
local notation "A" => Q.D7.native
local notation "F" => selectedFibre x d n S hS hAb anchor hn Q.D7
local notation "H" => originalSelectedHodge x d n S hS hAb anchor hn Q
local notation "B" => (P).D28.native

def originalRealLeading (i : (A).Chart) (j : Fin 4) (z : E4) :
    Matrix (Fin 12) (Fin 12) ℝ :=
  clmMatrix (originalAdjointCoefficient x d n S hS hAb pos anchor hn Q hReduction i j z)

def originalRealZero (i : (A).Chart) (z : E4) : Matrix (Fin 12) (Fin 12) ℝ :=
  clmMatrix (originalAdjointZeroCoefficient x d n S hS hAb pos anchor hn Q hReduction i z)

def originalComplexLeading (i : (A).Chart) : Fin 4 → E4 → Mat 12 :=
  complexifyCoefficients (originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i)

def originalComplexZero (i : (A).Chart) (z : E4) : Mat 12 :=
  complexifyMatrix (originalRealZero x d n S hS hAb pos anchor hn Q hReduction i z)

def frequencyCovector (ξ : E4) : E4 →L[ℝ] ℝ := innerSL ℝ ξ

theorem frequencyCovector_basis (ξ : E4) (j : Fin 4) :
    frequencyCovector ξ (EuclideanSpace.basisFun (Fin 4) ℝ j) = ξ j :=
  EuclideanSpace.inner_basisFun_real (Fin 4) ξ j

theorem frequencyCovector_ne_zero (ξ : E4) (hξ : ξ ≠ 0) : frequencyCovector ξ ≠ 0 := by
  intro h
  apply hξ
  ext j
  change ξ j = 0
  have he := congrArg (fun L : E4 →L[ℝ] ℝ => L (EuclideanSpace.basisFun (Fin 4) ℝ j)) h
  simpa only [frequencyCovector_basis, zero_apply] using he

theorem originalRealLeading_columns (i : (A).Chart) (j : Fin 4) (z : E4) (a b : Fin 12) :
    originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i j z a b =
      originalAdjointCoefficient x d n S hS hAb pos anchor hn Q hReduction i j z
        (EuclideanSpace.basisFun (Fin 12) ℝ b) a :=
  clmMatrix_columns _ a b

theorem originalRealZero_columns (i : (A).Chart) (z : E4) (a b : Fin 12) :
    originalRealZero x d n S hS hAb pos anchor hn Q hReduction i z a b =
      originalAdjointZeroCoefficient x d n S hS hAb pos anchor hn Q hReduction i z
        (EuclideanSpace.basisFun (Fin 12) ℝ b) a :=
  clmMatrix_columns _ a b

theorem originalRealLeading_smooth (i : (A).Chart) (j : Fin 4) :
    ContDiffOn ℝ ∞ (originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i j)
      ((A).domain i) :=
  clmMatrixCLM.contDiff.comp_contDiffOn
    (originalAdjointCoefficient_smooth x d n S hS hAb pos anchor hn Q hReduction i j)

theorem originalRealZero_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalRealZero x d n S hS hAb pos anchor hn Q hReduction i)
      ((A).domain i) :=
  clmMatrixCLM.contDiff.comp_contDiffOn
    (originalAdjointZeroCoefficient_smooth x d n S hS hAb pos anchor hn Q hReduction i)

theorem originalComplexLeading_smooth (i : (A).Chart) (j : Fin 4) :
    ContDiffOn ℝ ∞ (originalComplexLeading x d n S hS hAb pos anchor hn Q hReduction i j)
      ((A).domain i) :=
  complexifyCLM.contDiff.comp_contDiffOn
    (originalRealLeading_smooth x d n S hS hAb pos anchor hn Q hReduction i j)

theorem originalComplexZero_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (originalComplexZero x d n S hS hAb pos anchor hn Q hReduction i)
      ((A).domain i) :=
  complexifyCLM.contDiff.comp_contDiffOn
    (originalRealZero_smooth x d n S hS hAb pos anchor hn Q hReduction i)

theorem originalRealLeading_symbol (i : (A).Chart) (z ξ : E4) :
    (∑ j, ξ j • originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i j z) =
      clmMatrix (originalPhysicalAdjointSymbol x d n S hS hAb pos anchor hn Q hReduction
        i z (frequencyCovector ξ)) := by
  apply Matrix.toEuclideanLin.injective
  ext v : 1
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    originalRealLeading, clmMatrix_action]
  have h := P038.PrincipalCoordinateAlgebra.contracted_coordinates
    (originalPhysicalSource x d n S hS hAb pos anchor hn Q hReduction i z)
    (nativeAdjointFirstJet (V := F) Q.D8.metric i z)
    (originalPhysicalTargetInverse x d n S hS hAb pos anchor hn Q hReduction i z)
    (frequencyCovector ξ) v
  simp only [frequencyCovector_basis] at h
  exact h

theorem original_p1dag_readback (i : (A).Chart) (z ξ : E4) :
    p1dag (originalComplexLeading x d n S hS hAb pos anchor hn Q hReduction i) z ξ =
      fourierFactor • complexifyMatrix
        (clmMatrix (originalPhysicalAdjointSymbol x d n S hS hAb pos anchor hn Q hReduction
          i z (frequencyCovector ξ))) := by
  rw [← originalRealLeading_symbol x d n S hS hAb pos anchor hn Q hReduction i z ξ]
  change fourierFactor • (∑ j, (ξ j : ℂ) • complexifyMatrix
    (originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i j z)) = _
  congr 1
  change _ = complexifyCLM (∑ j, ξ j •
    originalRealLeading x d n S hS hAb pos anchor hn Q hReduction i j z)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (complexify_real_smul (ξ j) _).symm

def originalFourierInverse (i : (A).Chart) (z ξ : E4) : Mat 12 :=
  fourierFactor⁻¹ • complexifyMatrix
    (clmMatrix (originalAdjointSymbolInverse x d n S anchor hn Q i z (frequencyCovector ξ)))

theorem original_real_symbol_inverse_right (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (ξ : E4) (hξ : ξ ≠ 0) :
    clmMatrix (originalPhysicalAdjointSymbol x d n S hS hAb pos anchor hn Q hReduction
      i z (frequencyCovector ξ)) *
    clmMatrix (originalAdjointSymbolInverse x d n S anchor hn Q i z (frequencyCovector ξ)) = 1 := by
  rw [← clmMatrix_comp]
  have h : (originalPhysicalAdjointSymbol x d n S hS hAb pos anchor hn Q hReduction
      i z (frequencyCovector ξ)).comp
    (originalAdjointSymbolInverse x d n S anchor hn Q i z (frequencyCovector ξ)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 12)) := by
    ext v : 1
    exact originalAdjointSymbol_inverse_right x d n S hS hAb pos anchor hn Q hReduction
      i z hz (frequencyCovector ξ) (frequencyCovector_ne_zero ξ hξ) v
  rw [h, clmMatrix_id]

theorem original_real_symbol_inverse_left (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (ξ : E4) (hξ : ξ ≠ 0) :
    clmMatrix (originalAdjointSymbolInverse x d n S anchor hn Q i z (frequencyCovector ξ)) *
    clmMatrix (originalPhysicalAdjointSymbol x d n S hS hAb pos anchor hn Q hReduction
      i z (frequencyCovector ξ)) = 1 := by
  rw [← clmMatrix_comp]
  have h : (originalAdjointSymbolInverse x d n S anchor hn Q i z (frequencyCovector ξ)).comp
    (originalPhysicalAdjointSymbol x d n S hS hAb pos anchor hn Q hReduction
      i z (frequencyCovector ξ)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 12)) := by
    ext v : 1
    exact originalAdjointSymbol_inverse_left x d n S hS hAb pos anchor hn Q hReduction
      i z hz (frequencyCovector ξ) (frequencyCovector_ne_zero ξ hξ) v
  rw [h, clmMatrix_id]

theorem original_p1dag_inverse_right (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (ξ : E4) (hξ : ξ ≠ 0) :
    p1dag (originalComplexLeading x d n S hS hAb pos anchor hn Q hReduction i) z ξ *
      originalFourierInverse x d n S anchor hn Q i z ξ = 1 := by
  rw [original_p1dag_readback, originalFourierInverse,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ fourierFactor_ne_zero, one_smul, ← complexify_mul,
    original_real_symbol_inverse_right x d n S hS hAb pos anchor hn Q hReduction i z hz ξ hξ,
    complexify_one]

theorem original_p1dag_inverse_left (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (ξ : E4) (hξ : ξ ≠ 0) :
    originalFourierInverse x d n S anchor hn Q i z ξ *
      p1dag (originalComplexLeading x d n S hS hAb pos anchor hn Q hReduction i) z ξ = 1 := by
  rw [original_p1dag_readback, originalFourierInverse,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ fourierFactor_ne_zero, one_smul, ← complexify_mul,
    original_real_symbol_inverse_left x d n S hS hAb pos anchor hn Q hReduction i z hz ξ hξ,
    complexify_one]

theorem original_inversePrincipal_exact (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (ξ : E4) (hξ : ξ ≠ 0) :
    inversePrincipal (originalComplexLeading x d n S hS hAb pos anchor hn Q hReduction i) z ξ =
      originalFourierInverse x d n S anchor hn Q i z ξ := by
  rw [inversePrincipal_at_nonzero _ z ξ hξ]
  exact Matrix.inv_eq_right_inv
    (original_p1dag_inverse_right x d n S hS hAb pos anchor hn Q hReduction i z hz ξ hξ)

theorem original_p1dag_isUnit (i : (A).Chart) (z : E4)
    (hz : z ∈ (A).domain i) (ξ : E4) (hξ : ξ ≠ 0) :
    IsUnit (p1dag (originalComplexLeading x d n S hS hAb pos anchor hn Q hReduction i) z ξ) := by
  exact ⟨⟨_,originalFourierInverse x d n S anchor hn Q i z ξ,
    original_p1dag_inverse_right x d n S hS hAb pos anchor hn Q hReduction i z hz ξ hξ,
    original_p1dag_inverse_left x d n S hS hAb pos anchor hn Q hReduction i z hz ξ hξ⟩,rfl⟩

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P046Physical
