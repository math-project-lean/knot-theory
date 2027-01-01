import P046BoundaryFinal
import P046CompositionBoundaryFormalAdjoint

/-! RD02's actual original connection is retained in every exterior degree.
The fixed P046 principal symbol, metric frame and half density are reused.
Its old flat-coordinate zero term is augmented by the literal original
BoundaryActualConnection coefficient and its physical adjoint. No parallel
frame, zero-connection identification, or new ellipticity premise is used. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxErrors 100
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise InnerProductSpace
open KnotHolonomy.ContractRevision20261117.SourceForward0306

namespace P053.BoundaryFullColour
open NativeEuclideanL2 P038Geometry

/-- One identical coefficient action in each of the eight genuine exterior
slots. The flattening is the fixed rank-24 real coordinate equivalence. -/
def action (L : NativeE 3 →L[ℝ] NativeE 3) : NativeE 24 →L[ℝ] NativeE 24 :=
  (flattenEuclidean 8 3).toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi (fun j : Fin 8 => L.comp (ContinuousLinearMap.proj j))).comp
      (flattenEuclidean 8 3).symm.toContinuousLinearMap)

theorem action_apply (L : NativeE 3 →L[ℝ] NativeE 3) (v : NativeE 24) :
    action L v = flattenEuclidean 8 3
      (fun j => L ((flattenEuclidean 8 3).symm v j)) := rfl

def actionLinear : (NativeE 3 →L[ℝ] NativeE 3) →ₗ[ℝ]
    (NativeE 24 →L[ℝ] NativeE 24) where
  toFun := action
  map_add' L K := by
    ext v : 1
    simp only [action_apply,ContinuousLinearMap.add_apply,← map_add] <;> rfl
  map_smul' r L := by
    ext v : 1
    simp only [action_apply,ContinuousLinearMap.smul_apply,RingHom.id_apply]
    rw [← (flattenEuclidean 8 3).map_smul]
    apply congrArg (flattenEuclidean 8 3)
    funext j
    simp only [Pi.smul_apply]

def actionCLM : (NativeE 3 →L[ℝ] NativeE 3) →L[ℝ]
    (NativeE 24 →L[ℝ] NativeE 24) := actionLinear.toContinuousLinearMap

end P053.BoundaryFullColour

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RD02Actual
open Geometry Geometry.GG26CanonicalFibre Geometry.GG26 Geometry.GG17
open KnotHolonomy.FullContracts20261013.ASDGeometry
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261125.P003
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace
open P038Geometry P037OriginalFlat P046.ExteriorSymbol
open P046.BoundaryExteriorCoordinates P046.SymbolFourier I07FourierCore
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
open P046RD02 P038.Cutoffs P038.SignedFourier NativeEuclideanL2

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle) (side : Bool)
local notation "A" => BoundaryActualAtlas.atlas S hS side
local notation "F0" => InitialFibre x d S hS hAb anchor
local notation "U" => fullNormalization x d S hS hAb anchor side
local notation "Vinv" => fullNormalizationInverse x d S hS hAb anchor side
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- Literal Cartan/real LOWER/imaginary LOWER coordinates of the existing
HilbertSU2 coefficient fibre, compared with the original InitialFibre. -/
def nativeColour : F0 ≃ₗᵢ[ℝ] HilbertSU2 :=
  (originalColour x d S hS hAb anchor).trans P038.BoundaryCoordinates.colour.symm

theorem nativeColour_probes (v : F0) :
    P038.BoundaryCoordinates.colour (nativeColour x d S hS hAb anchor v) =
      originalColour x d S hS hAb anchor v :=
  P038.BoundaryCoordinates.colour.apply_symm_apply _

/-- Constant change from the original HilbertSU2 coefficient to the same
InitialFibre. This retains the actual connection, including its axis values. -/
def nativeCoefficientConjugation : (HilbertSU2 →L[ℝ] HilbertSU2) →ₗ[ℝ]
    (F0 →L[ℝ] F0) where
  toFun L := (nativeColour x d S hS hAb anchor).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.comp (nativeColour x d S hS hAb anchor).toContinuousLinearEquiv.toContinuousLinearMap)
  map_add' L K := by
    ext v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,map_add]
  map_smul' r L := by
    ext v
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,map_smul,
      RingHom.id_apply]

def nativeConnection : NativeFiniteJets.LocalConnectionCoefficients A (fun _ => F0) where
  coefficient i z := (nativeCoefficientConjugation x d S hS hAb anchor).toContinuousLinearMap.comp
    ((BoundaryActualConnection.connection S hS side).coefficient i z)
  christoffel := (BoundaryActualConnection.connection S hS side).christoffel

theorem nativeConnection_readback (i : (A).Chart) (z v : (A).Model) (a : F0) :
    nativeColour x d S hS hAb anchor
      ((nativeConnection x d S hS hAb anchor side).coefficient i z v a) =
    (BoundaryActualConnection.connection S hS side).coefficient i z v
      (nativeColour x d S hS hAb anchor a) :=
  (nativeColour x d S hS hAb anchor).apply_symm_apply _

theorem nativeConnection_christoffel :
    (nativeConnection x d S hS hAb anchor side).christoffel =
      (BoundaryActualConnection.connection S hS side).christoffel := rfl

/-- This coefficient is the original fixed P003 connection, without any
claim that its chart matrix vanishes. The same map acts on every degree. -/
def colourConnection (i : (A).Chart) (z : (A).Model) (j : Fin 3) :
    NativeE 3 →L[ℝ] NativeE 3 :=
  P038.BoundaryCoordinates.colour.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (((BoundaryActualConnection.connection S hS side).coefficient i z (e j)).comp
      P038.BoundaryCoordinates.colour.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem colourConnection_smooth (i : (A).Chart) (j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => colourConnection x d S hS side i z j) ((A).domain i) := by
  exact contDiffOn_const.clm_comp
    (((BoundaryActualConnection.coefficient_smooth S hS side i).clm_apply contDiffOn_const).clm_comp
      contDiffOn_const)

theorem nativeConnection_coordinates (i : (A).Chart) (z : (A).Model) (j : Fin 3) (a : F0) :
    originalColour x d S hS hAb anchor
      ((nativeConnection x d S hS hAb anchor side).coefficient i z (e j) a) =
      colourConnection x d S hS side i z j (originalColour x d S hS hAb anchor a) := by
  rw [← nativeColour_probes x d S hS hAb anchor,
    nativeConnection_readback x d S hS hAb anchor side]
  change P038.BoundaryCoordinates.colour
    ((BoundaryActualConnection.connection S hS side).coefficient i z (e j)
      (nativeColour x d S hS hAb anchor a)) =
    P038.BoundaryCoordinates.colour
      ((BoundaryActualConnection.connection S hS side).coefficient i z (e j)
        (P038.BoundaryCoordinates.colour.symm (originalColour x d S hS hAb anchor a)))
  rfl

def gradedColour (L : F0 →L[ℝ] F0)
    (form : ActualGraded x d S hS hAb anchor side) : ActualGraded x d S hS hAb anchor side :=
  fun q => L.compContinuousAlternatingMap (form q)

/-- Every one of the eight independent exterior slots carries the same
actual coefficient action; no degree or derivative slot is discarded. -/
theorem fixedCoordinates_nativeConnection (i : (A).Chart) (z : (A).Model) (j : Fin 3)
    (form : ActualGraded x d S hS hAb anchor side) :
    fixedCoordinates x d S hS hAb anchor side
      (gradedColour x d S hS hAb anchor side
        ((nativeConnection x d S hS hAb anchor side).coefficient i z (e j)) form) =
    P053.BoundaryFullColour.action (colourConnection x d S hS side i z j)
      (fixedCoordinates x d S hS hAb anchor side form) := by
  rw [P053.BoundaryFullColour.action_apply]
  change flattenEuclidean 8 3
      (fun k => originalColour x d S hS hAb anchor
        (readout (e).toBasis
          (gradedColour x d S hS hAb anchor side
            ((nativeConnection x d S hS hAb anchor side).coefficient i z (e j)) form) k)) =
    flattenEuclidean 8 3
      (fun k => colourConnection x d S hS side i z j
        ((flattenEuclidean 8 3).symm (flattenEuclidean 8 3
          (fun l => originalColour x d S hS hAb anchor (readout (e).toBasis form l))) k))
  rw [ContinuousLinearEquiv.symm_apply_apply]
  apply congrArg (flattenEuclidean 8 3)
  funext k
  fin_cases k <;>
    exact nativeConnection_coordinates x d S hS hAb anchor side i z j _

def rawConnectionExterior (i : (A).Chart) (z : (A).Model) :
    NativeE 24 →L[ℝ] NativeE 24 :=
  ∑ j : Fin 3, (fixedExteriorCoefficient x d S hS side j).comp
    (P053.BoundaryFullColour.action (colourConnection x d S hS side i z j))

theorem rawConnectionExterior_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (rawConnectionExterior x d S hS side i) ((A).domain i) := by
  apply ContDiffOn.sum
  intro j _
  exact contDiffOn_const.clm_comp
    (P053.BoundaryFullColour.actionCLM.contDiff.comp_contDiffOn
      (colourConnection_smooth x d S hS side i j))

def normalizedConnectionExterior (i : (A).Chart) (z : (A).Model) :
    NativeE 24 →L[ℝ] NativeE 24 :=
  (U i z).comp ((rawConnectionExterior x d S hS side i z).comp (Vinv i z))

theorem normalizedConnectionExterior_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (normalizedConnectionExterior x d S hS hAb anchor side i) ((A).domain i) :=
  (fullNormalization_smooth x d S hS hAb anchor side i).clm_comp
    ((rawConnectionExterior_smooth x d S hS side i).clm_comp
      (fullNormalizationInverse_smooth x d S hS hAb anchor side i))

def actualZeroCLM (i : (A).Chart) (z : (A).Model) : NativeE 24 →L[ℝ] NativeE 24 :=
  boundaryDeRhamZero x d S hS hAb anchor side i z +
    normalizedConnectionExterior x d S hS hAb anchor side i z +
    (normalizedConnectionExterior x d S hS hAb anchor side i z).adjoint

theorem actualZeroCLM_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (actualZeroCLM x d S hS hAb anchor side i) ((A).domain i) :=
  ((boundaryDeRhamZero_smooth x d S hS hAb anchor side i).add
    (normalizedConnectionExterior_smooth x d S hS hAb anchor side i)).add
    ((realAdjointCLM 24).contDiff.comp_contDiffOn
      (normalizedConnectionExterior_smooth x d S hS hAb anchor side i))

def actualZero (i : (A).Chart) (z : (A).Model) : P046.Composition.RealMat 24 :=
  clmMatrix (actualZeroCLM x d S hS hAb anchor side i z)

theorem actualZero_smooth (i : (A).Chart) :
    ContDiffOn ℝ ∞ (actualZero x d S hS hAb anchor side i) ((A).domain i) :=
  clmMatrixCLM.contDiff.comp_contDiffOn (actualZeroCLM_smooth x d S hS hAb anchor side i)

def normalizedActualDeRham (i : (A).Chart) (f : (A).Model → NativeE 24) (z : (A).Model) :
    NativeE 24 :=
  normalizedDeRham x d S hS hAb anchor side i f z +
    normalizedConnectionExterior x d S hS hAb anchor side i z (f z) +
    (normalizedConnectionExterior x d S hS hAb anchor side i z).adjoint (f z)

def normalizedCovariantExterior (i : (A).Chart) (f : (A).Model → NativeE 24)
    (z : (A).Model) : NativeE 24 :=
  normalizedExterior x d S hS hAb anchor side i f z +
    normalizedConnectionExterior x d S hS hAb anchor side i z (f z)

def normalizedCovariantCodifferential (i : (A).Chart) (f : (A).Model → NativeE 24)
    (z : (A).Model) : NativeE 24 :=
  normalizedCodifferential x d S hS hAb anchor side i f z +
    (normalizedConnectionExterior x d S hS hAb anchor side i z).adjoint (f z)

/-- The fixed compact-test Green formula is called with the actual C_j
zero term. Its adjoint keeps every derivative of the original principal
matrix; the added connection term is exactly the pointwise Hilbert adjoint. -/
theorem normalized_covariant_d_delta_adjoint (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (u : (A).Model → NativeE 24)
    (hu : Differentiable ℝ u) (hdu : Continuous (fderiv ℝ u))
    (v : P046.LocalTranspose.Test 3 24) (hv : tsupport v ⊆ c.middle.carrier) :
    (∫ z, inner ℝ (normalizedCovariantExterior x d S hS hAb anchor side i u z) (v z)) =
      ∫ z, inner ℝ (u z) (normalizedCovariantCodifferential x d S hS hAb anchor side i v z) := by
  let W := normalizedExteriorLeading x d S hS side i
  let B := fun z => normalizedExteriorZero x d S hS hAb anchor side i z +
    normalizedConnectionExterior x d S hS hAb anchor side i z
  have hB : ContDiffOn ℝ ∞ B ((A).domain i) :=
    (normalizedExteriorZero_smooth x d S hS hAb anchor side i).add
      (normalizedConnectionExterior_smooth x d S hS hAb anchor side i)
  have he (z : (A).Model) :
      inner ℝ (normalizedCovariantExterior x d S hS hAb anchor side i u z) (v z) =
        inner ℝ (P046.LocalTranspose.originalDifferential («A» := A) W B u z) (v z) := by
    by_cases hz : z ∈ (A).domain i
    · rw [normalizedCovariantExterior,normalizedExterior_coefficients x d S hS hAb anchor side i u z hz (hu z)]
      congr 1
      simp only [P046.LocalTranspose.originalDifferential,W,B,
        ContinuousLinearMap.add_apply,EuclideanSpace.basisFun_apply]
      exact add_assoc _ _ _
    · have hv0 : v z = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hz (c.middle.carrier_subset (hv h)))
      simp only [hv0,inner_zero_right]
  have ht (z : (A).Model) :
      P046.LocalTranspose.originalFormalTranspose («A» := A) W B v z =
        normalizedCovariantCodifferential x d S hS hAb anchor side i v z := by
    simp only [P046.LocalTranspose.originalFormalTranspose,normalizedCovariantCodifferential,
      normalizedCodifferential,W,B,map_add,
      ContinuousLinearMap.add_apply,EuclideanSpace.basisFun_apply]
    abel
  calc
    _ = ∫ z, inner ℝ (P046.LocalTranspose.originalDifferential («A» := A) W B u z) (v z) :=
      integral_congr_ae (Filter.Eventually.of_forall he)
    _ = ∫ z, inner ℝ (u z) (P046.LocalTranspose.originalFormalTranspose («A» := A) W B v z) :=
      P046.LocalTranspose.integral_original_differential_formalTranspose c W
        (normalizedExteriorLeading_smooth x d S hS side i) B hB u hu hdu v hv
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun z =>
      congrArg (inner ℝ (u z)) (ht z))

theorem normalizedActualDeRham_coefficients (i : (A).Chart)
    (f : (A).Model → NativeE 24) (z : (A).Model) (hz : z ∈ (A).domain i)
    (hf : DifferentiableAt ℝ f z) :
    normalizedActualDeRham x d S hS hAb anchor side i f z =
      P046.Composition.realDifferential (boundaryRealLeading x d S hS side i)
        (actualZero x d S hS hAb anchor side i) f z := by
  rw [normalizedActualDeRham,normalizedDeRham_realDifferential x d S hS hAb anchor side i f z hz hf]
  simp only [P046.Composition.realDifferential,actualZero,actualZeroCLM,
    clmMatrix_action,boundaryDeRhamRealZero,ContinuousLinearMap.add_apply]
  abel

def actualMetricExterior (i : (A).Chart) (f : (A).Model → NativeE 24) (z : (A).Model) :
    NativeE 24 := fixedExterior x d S hS hAb anchor side f z +
      rawConnectionExterior x d S hS side i z (f z)

/-- Literal covariant exterior derivative d_C in all degrees: the old
exterior derivative plus sum_j dx_j wedge C_j acting on each colour slot. -/
def covariantFullExterior (i : (A).Chart) (f : (A).Model → NativeE 24) (z : (A).Model) :
    ActualGraded x d S hS hAb anchor side :=
  localFullExterior x d S hS hAb anchor side f z +
    ∑ j : Fin 3, gradedWedge (fixedCovector x d S hS side j)
      (gradedColour x d S hS hAb anchor side
        ((nativeConnection x d S hS hAb anchor side).coefficient i z (e j))
        ((fixedCoordinates x d S hS hAb anchor side).symm (f z)))

theorem covariantFullExterior_readback (i : (A).Chart) (f : (A).Model → NativeE 24)
    (z : (A).Model) :
    fixedCoordinates x d S hS hAb anchor side
      (covariantFullExterior x d S hS hAb anchor side i f z) =
      actualMetricExterior x d S hS hAb anchor side i f z := by
  rw [covariantFullExterior,map_add,map_sum]
  unfold actualMetricExterior fixedExterior rawConnectionExterior
  congr 1
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fixedCoordinates_wedge,fixedCoordinates_nativeConnection,
    LinearEquiv.apply_symm_apply]
  rfl

theorem actualMetricExterior_all_degrees (i : (A).Chart) (f : (A).Model → NativeE 24)
    (z : (A).Model) (q : ℕ) (v : Fin q → (A).Model) :
    (fixedCoordinates x d S hS hAb anchor side).symm
        (actualMetricExterior x d S hS hAb anchor side i f z) q v =
      covariantFullExterior x d S hS hAb anchor side i f z q v := by
  rw [← covariantFullExterior_readback,LinearEquiv.symm_apply_apply]

/-- The added zero term's adjoint is taken in the same physical metric and
density. In normalized coordinates it is exactly the Hilbert adjoint. -/
def actualMetricCodifferential (i : (A).Chart) (f : (A).Model → NativeE 24) (z : (A).Model) :
    NativeE 24 := originalMetricCodifferential x d S hS hAb anchor side i f z +
      Vinv i z ((normalizedConnectionExterior x d S hS hAb anchor side i z).adjoint
        (U i z (f z)))

def actualMetricDeRham (i : (A).Chart) (f : (A).Model → NativeE 24) (z : (A).Model) :
    NativeE 24 := actualMetricExterior x d S hS hAb anchor side i f z +
      actualMetricCodifferential x d S hS hAb anchor side i f z

theorem actualMetricCodifferential_readback (i : (A).Chart)
    (v : (A).Model → NativeE 24) (hv : tsupport v ⊆ (A).domain i) (z : (A).Model) :
    actualMetricCodifferential x d S hS hAb anchor side i (fun y => Vinv i y (v y)) z =
      Vinv i z (normalizedCovariantCodifferential x d S hS hAb anchor side i v z) := by
  rw [actualMetricCodifferential,
    originalMetricCodifferential_readback x d S hS hAb anchor side i v hv z]
  have hz := congrFun (normalization_inverse_field x d S hS hAb anchor side i v hv) z
  rw [hz,normalizedCovariantCodifferential,map_add]

theorem normalizedCovariantCodifferential_support (i : (A).Chart)
    (v : (A).Model → NativeE 24) :
    tsupport (normalizedCovariantCodifferential x d S hS hAb anchor side i v) ⊆ tsupport v := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra h
  have hv : v z = 0 := image_eq_zero_of_notMem_tsupport h
  have hd : normalizedCodifferential x d S hS hAb anchor side i v z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hh => h
      (normalizedCodifferential_support x d S hS hAb anchor side i v hh))
  exact hz (by simp only [normalizedCovariantCodifferential,hv,hd,map_zero,add_zero])

/-- RD01's literal physical d_C / delta_C Green identity, using the same
original boundary metric, chart-order density, full exterior coordinates
and fixed compact tests. No graph or regularity conclusion is a premise. -/
theorem actual_metric_d_delta_adjoint (i : (A).Chart) {K : Set (A).Model}
    (c : NestedCutoffs A i K) (u : (A).Model → NativeE 24)
    (hu : Differentiable ℝ u) (hdu : Continuous (fderiv ℝ u))
    (v : P046.LocalTranspose.Test 3 24) (hv : tsupport v ⊆ c.middle.carrier) :
    (∫ z, originalBoundaryPairing x d S hS hAb anchor side i z
      (actualMetricExterior x d S hS hAb anchor side i (fun y => Vinv i y (u y)) z)
      (Vinv i z (v z))) =
      ∫ z, originalBoundaryPairing x d S hS hAb anchor side i z (Vinv i z (u z))
        (actualMetricCodifferential x d S hS hAb anchor side i (fun y => Vinv i y (v y)) z) := by
  have hvU : tsupport v ⊆ (A).domain i := hv.trans c.middle.carrier_subset
  have hdU : tsupport (normalizedCovariantCodifferential x d S hS hAb anchor side i v) ⊆
      (A).domain i :=
    (normalizedCovariantCodifferential_support x d S hS hAb anchor side i v).trans hvU
  have hleft (z : (A).Model) :
      originalBoundaryPairing x d S hS hAb anchor side i z
        (actualMetricExterior x d S hS hAb anchor side i (fun y => Vinv i y (u y)) z)
        (Vinv i z (v z)) =
      inner ℝ (normalizedCovariantExterior x d S hS hAb anchor side i u z) (v z) := by
    by_cases hz : z ∈ (A).domain i
    · rw [← fullNormalization_inner x d S hS hAb anchor side i z hz,
        fullNormalization_inverse x d S hS hAb anchor side i z hz,
        actualMetricExterior,map_add]
      rfl
    · have hv0 : v z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hvU h))
      simp only [hv0,map_zero,originalBoundaryPairing_zero_right,inner_zero_right]
  have hright (z : (A).Model) :
      originalBoundaryPairing x d S hS hAb anchor side i z (Vinv i z (u z))
        (actualMetricCodifferential x d S hS hAb anchor side i (fun y => Vinv i y (v y)) z) =
      inner ℝ (u z) (normalizedCovariantCodifferential x d S hS hAb anchor side i v z) := by
    rw [actualMetricCodifferential_readback x d S hS hAb anchor side i v hvU z]
    by_cases hz : z ∈ (A).domain i
    · exact originalBoundaryPairing_inverse x d S hS hAb anchor side i z hz _ _
    · have hd0 : normalizedCovariantCodifferential x d S hS hAb anchor side i v z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hz (hdU h))
      simp only [hd0,map_zero,originalBoundaryPairing_zero_right,inner_zero_right]
  calc
    _ = ∫ z, inner ℝ (normalizedCovariantExterior x d S hS hAb anchor side i u z) (v z) :=
      integral_congr_ae (Filter.Eventually.of_forall hleft)
    _ = ∫ z, inner ℝ (u z) (normalizedCovariantCodifferential x d S hS hAb anchor side i v z) :=
      normalized_covariant_d_delta_adjoint x d S hS hAb anchor side i c u hu hdu v hv
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun z => (hright z).symm)

theorem actualMetricDeRham_readback (i : (A).Chart) (f : (A).Model → NativeE 24)
    (hf : tsupport f ⊆ (A).domain i) (z : (A).Model) (hz : z ∈ (A).domain i) :
    U i z (actualMetricDeRham x d S hS hAb anchor side i (fun y => Vinv i y (f y)) z) =
      normalizedActualDeRham x d S hS hAb anchor side i f z := by
  have hold := originalMetricDeRham_readback x d S hS hAb anchor side i f hf z hz
  rw [originalMetricDeRham,map_add] at hold
  simp only [actualMetricDeRham,actualMetricExterior,actualMetricCodifferential,map_add,
    fullNormalization_inverse x d S hS hAb anchor side i z hz]
  change U i z (fixedExterior x d S hS hAb anchor side (fun y => Vinv i y (f y)) z) +
      normalizedConnectionExterior x d S hS hAb anchor side i z (f z) +
      (U i z (originalMetricCodifferential x d S hS hAb anchor side i
        (fun y => Vinv i y (f y)) z) +
      (normalizedConnectionExterior x d S hS hAb anchor side i z).adjoint (f z)) = _
  unfold normalizedActualDeRham
  rw [← hold]
  abel

theorem connection_adjoint_pairing (i : (A).Chart) (z : (A).Model)
    (hz : z ∈ (A).domain i) (a b : NativeE 24) :
    originalBoundaryPairing x d S hS hAb anchor side i z
      (rawConnectionExterior x d S hS side i z (Vinv i z a)) (Vinv i z b) =
    originalBoundaryPairing x d S hS hAb anchor side i z (Vinv i z a)
      (Vinv i z ((normalizedConnectionExterior x d S hS hAb anchor side i z).adjoint b)) := by
  rw [← fullNormalization_inner x d S hS hAb anchor side i z hz,
    ← fullNormalization_inner x d S hS hAb anchor side i z hz]
  simp only [fullNormalization_inverse x d S hS hAb anchor side i z hz]
  change inner ℝ (normalizedConnectionExterior x d S hS hAb anchor side i z a) b =
    inner ℝ a ((normalizedConnectionExterior x d S hS hAb anchor side i z).adjoint b)
  exact (ContinuousLinearMap.adjoint_inner_right
    (normalizedConnectionExterior x d S hS hAb anchor side i z) a b).symm

#print axioms actualZero_smooth
#print axioms nativeConnection_readback
#print axioms actualMetricExterior_all_degrees
#print axioms actual_metric_d_delta_adjoint
#print axioms normalizedActualDeRham_coefficients
#print axioms actualMetricDeRham_readback
#print axioms connection_adjoint_pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RD02Actual
