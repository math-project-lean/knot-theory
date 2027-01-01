import GeometryAdjointRegularity
import I07NativeCovariantCoefficients
import P046SymbolFourier
import P046CompositionReal

/-! The full normalized native adjoint in any actual I06 frame/density
maps. Its leading and lower matrices are computed, including the derivative
of the inverse target frame, the density and the entire original weight.
The P038 scalar sign and sqrt(2) target factor are retained literally. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option maxErrors 12
open Set Function Filter
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets P038Geometry I07FirstOrderTransport

namespace P053.NativeNormalizedCoefficients
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {F : A.Chart → Type v}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F) (metric : NativeMetricData A)
  (C : LocalConnectionCoefficients A F) (i : A.Chart)

def nativeLeading (j : Fin A.dimension) (z : A.Model) : (F i × NativeAlternating A.dimension 2 (F i)) →L[ℝ] NativeOrdered A.dimension 1 (F i) :=
  (nativeAdjointFirstJet (V:=F) metric i z).comp
    (I07NativeCovariantCoefficients.injectDerivative j)

/-- Native normalized P†, with no frame, density or weight suppressed. -/
theorem native_differential (f : A.Model → (F i × NativeAlternating A.dimension 2 (F i))) (z : A.Model)
    (hf : DifferentiableAt ℝ f z) :
    nativeNormalizedAdjoint metric C i f z =
      I07FirstOrderTransport.differential (nativeLeading (F:=F) metric i)
        (nativeAdjointZeroJet B metric C i) f z := by
  rw [nativeNormalizedAdjoint_firstJet B metric C i f z hf]
  have hj := I07NativeCovariantCoefficients.jet_sum_coordinates (fderiv ℝ f z)
  rw [hj,map_sum]
  rfl

include B in
theorem nativeLeading_smooth (j : Fin A.dimension) :
    ContDiffOn ℝ ∞ (nativeLeading (F:=F) metric i j) (A.domain i) := by
  letI : FiniteDimensional ℝ (F i) := B.finiteDimensional i
  letI : FiniteDimensional ℝ (NativeOrdered A.dimension 2 (F i)) :=
    FiniteDimensional.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ))
      ContinuousMultilinearMap.toMultilinearMap_injective
  letI : FiniteDimensional ℝ (NativeAlternating A.dimension 2 (F i)) :=
    FiniteDimensional.of_injective
      (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).toLinearMap
      ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  apply contDiffOn_clm_apply.mpr
  intro v
  exact nativeAdjointFirstJet_apply_smooth B metric i
    (fun _ => I07NativeCovariantCoefficients.injectDerivative j v) contDiffOn_const

variable {r : ℕ}
  (source : A.Model → NativeOrdered A.dimension 1 (F i) →L[ℝ] NativeE r)
  (targetInverse : A.Model → NativeE r →L[ℝ] (F i × NativeAlternating A.dimension 2 (F i)))

def leading (j : Fin A.dimension) (z : A.Model) : NativeE r →L[ℝ] NativeE r :=
  I07FirstOrderTransport.leading source (nativeLeading (F:=F) metric i) targetInverse j z

def weightedZero (φ : A.Model → ℝ) (z : A.Model) : NativeE r →L[ℝ] NativeE r :=
  I07FirstOrderTransport.zeroOrder (weightedOutput φ source) (nativeLeading (F:=F) metric i)
    (nativeAdjointZeroJet B metric C i) (weightedInverseInput φ targetInverse) z

def realLeading (j : Fin A.dimension) (z : A.Model) : P046.Composition.RealMat r :=
  P046.SymbolFourier.clmMatrix (leading metric i source targetInverse j z)

def realZero (φ : A.Model → ℝ) (z : A.Model) : P046.Composition.RealMat r :=
  P046.SymbolFourier.clmMatrix (weightedZero B metric C i source targetInverse φ z)

/-- The complete physical coefficient formula is a proved output. In
particular it is not required from the weak-graph receiving caller. -/
theorem weighted_coefficients (φ : A.Model → ℝ) (f : A.Model → NativeE r)
    (z : A.Model) (hφ : DifferentiableAt ℝ φ z) (hne : φ z ≠ 0)
    (hT : DifferentiableAt ℝ targetInverse z) (hf : DifferentiableAt ℝ f z) :
    source z (φ z • nativeNormalizedAdjoint metric C i
      (fun y => (φ y)⁻¹ • targetInverse y (f y)) z) =
      P046.Composition.realDifferential (realLeading metric i source targetInverse)
        (realZero B metric C i source targetInverse φ) f z := by
  have hinput : DifferentiableAt ℝ (fun y => (φ y)⁻¹ • targetInverse y (f y)) z :=
    (hφ.inv hne).smul (hT.clm_apply hf)
  rw [native_differential B metric C i _ z hinput]
  have h := weighted_differential_localization φ source (nativeLeading (F:=F) metric i)
    (nativeAdjointZeroJet B metric C i) targetInverse f z hφ hne hT hf
  refine h.trans ?_
  unfold I07FirstOrderTransport.differential P046.Composition.realDifferential
  apply congrArg₂ (fun a b => a+b)
  · apply Finset.sum_congr rfl
    intro j _
    rw [weighted_leading_eq φ source (nativeLeading (F:=F) metric i) targetInverse j z hne]
    exact (P046.SymbolFourier.clmMatrix_action
      (leading metric i source targetInverse j z) (fderiv ℝ f z (EuclideanSpace.single j 1))).symm
  · exact (P046.SymbolFourier.clmMatrix_action
      (weightedZero B metric C i source targetInverse φ z) (f z)).symm

variable
  (hS : ContDiffOn ℝ ∞ source (A.domain i))
  (hT : ContDiffOn ℝ ∞ targetInverse (A.domain i))
include B hS hT

theorem leading_smooth (j : Fin A.dimension) :
    ContDiffOn ℝ ∞ (leading metric i source targetInverse j) (A.domain i) :=
  hS.clm_comp ((nativeLeading_smooth B metric i j).clm_comp hT)

theorem realLeading_smooth (j : Fin A.dimension) :
    ContDiffOn ℝ ∞ (realLeading metric i source targetInverse j) (A.domain i) :=
  P046.SymbolFourier.clmMatrixCLM.contDiff.comp_contDiffOn
    (leading_smooth B metric i source targetInverse hS hT j)

theorem weightedZero_smooth (φ : A.Model → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (A.domain i)) (hne : ∀ z ∈ A.domain i, φ z ≠ 0)
    (hC : ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) :
    ContDiffOn ℝ ∞ (weightedZero B metric C i source targetInverse φ) (A.domain i) := by
  letI : IsBoundedSMul ℝ (NativeOrdered A.dimension 1 (F i) →L[ℝ] NativeE r) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := NativeOrdered A.dimension 1 (F i) →L[ℝ] NativeE r)
  letI : IsBoundedSMul ℝ (NativeE r →L[ℝ] (F i × NativeAlternating A.dimension 2 (F i))) :=
    NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := NativeE r →L[ℝ] (F i × NativeAlternating A.dimension 2 (F i)))
  have hL : ContDiffOn ℝ ∞ (weightedOutput φ source) (A.domain i) := hφ.smul hS
  have hR : ContDiffOn ℝ ∞ (weightedInverseInput φ targetInverse) (A.domain i) :=
    (hφ.inv hne).smul hT
  have hd := hR.fderiv_of_isOpen (m:=∞) (A.domain_open i) (by simp)
  apply hL.clm_comp
  apply ContDiffOn.add
  · exact (nativeAdjointZeroJet_smooth B metric C i hC hΓ).clm_comp hR
  · apply ContDiffOn.sum
    intro j _
    exact (nativeLeading_smooth B metric i j).clm_comp (hd.clm_apply contDiffOn_const)

theorem realZero_smooth (φ : A.Model → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (A.domain i)) (hne : ∀ z ∈ A.domain i, φ z ≠ 0)
    (hC : ContDiffOn ℝ ∞ (C.coefficient i) (A.domain i))
    (hΓ : ContDiffOn ℝ ∞ (C.christoffel i) (A.domain i)) :
    ContDiffOn ℝ ∞ (realZero B metric C i source targetInverse φ) (A.domain i) :=
  P046.SymbolFourier.clmMatrixCLM.contDiff.comp_contDiffOn
    (weightedZero_smooth B metric C i source targetInverse hS hT φ hφ hne hC hΓ)

#print axioms nativeLeading
#print axioms leading
#print axioms weightedZero
#print axioms weighted_coefficients
#print axioms realLeading_smooth
#print axioms realZero_smooth
end P053.NativeNormalizedCoefficients
