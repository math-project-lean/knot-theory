import P053SignedPrincipalSymbol
import P053RetainedPhysicalFrames
import P053NativeNormalizedCoefficients

/-! The exact retained physical P† principal symbol on the full original
atlas. Both original orientation signs, the genuine rank-nine Hodge
sector, sqrt(2), and the one normalized half-density are retained. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000
set_option maxRecDepth 4096
open Set Function
open scoped ContDiff Topology BigOperators Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open P038Geometry P046.SymbolMatrix P046.SymbolFourier I07FourierCore
namespace P053.SignedPhysicalSymbol
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

 theorem physical_rankOne (ε : ℝ) (hε : ε^2 = 1)
    (e : Fin 4 → E) (colour : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (S : (E [×1]→L[ℝ] V) →L[ℝ] EuclideanSpace ℝ (Fin 12))
    (T : EuclideanSpace ℝ (Fin 12) →L[ℝ] (V × (E [⋀^Fin 2]→L[ℝ] V)))
    (J : (E →L[ℝ] (V × (E [⋀^Fin 2]→L[ℝ] V))) →L[ℝ] (E [×1]→L[ℝ] V))
    (hS : ∀ p, S p = flattenEuclidean 4 3 (fun j => colour (p (fun _ => e j))))
    (hT0 : ∀ w, (T w).1 = ((normalizedTargetComponents colour).symm w).1)
    (hT2 : ∀ w, actualTwoFormFrameCoefficient (T w).2 e =
      SignedSelfDual.coefficients ε (((normalizedTargetComponents colour).symm w).2))
    (hJ : ∀ (ξ : E →L[ℝ] ℝ) (p : V × (E [⋀^Fin 2]→L[ℝ] V)) (k : Fin 4),
      J (ξ.smulRight p) (fun _ => e k) =
        ξ (e k) • p.1 - Real.sqrt 2 • ∑ j : Fin 4, ξ (e j) • p.2 ![e j,e k])
    (δ δi : ℝ) (hδ : δ * δi = 1) (ξ : E →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin 12)) :
    δ • S (J (ξ.smulRight (δi • T w))) =
      SignedPrincipalSymbol.signedAdjoint ε (fun j => ξ (e j)) w := by
  have hr : ξ.smulRight (δi • T w) = δi • ξ.smulRight (T w) := by
    ext v : 1
    change (ξ v) • (δi • T w) = δi • ((ξ v) • T w)
    exact smul_comm (ξ v) δi (T w)
  rw [hr,map_smul,map_smul,smul_smul,hδ,one_smul,hS]
  simp_rw [hJ]
  have h := SignedPrincipalSymbol.adjoint_rankOne_euclidean ε hε e ξ colour (T w).1 (T w).2
    (((normalizedTargetComponents colour).symm w).2) (hT2 w)
  rw [hT0] at h
  change _ = SignedPrincipalSymbol.signedAdjoint ε (fun j => ξ (e j))
    (normalizedTargetComponents colour ((normalizedTargetComponents colour).symm w)) at h
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [hT0]
  exact h
end P053.SignedPhysicalSymbol

namespace P053.RetainedPrincipalSymbol
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDGeometry
open KnotHolonomy.P002I02
open NativeFiniteJets RetainedFrame
universe u
variable {Knot : Representative} {d : ImmersedDisk Knot} {n : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions) [T2Space (Completion.Ambient d)]
local instance principalColourNorm : NormedAddCommGroup AdjointModel := inferInstance
local instance principalColourInner : InnerProductSpace ℝ AdjointModel := inferInstance
local instance principalColourSpace : NormedSpace ℝ AdjointModel := inferInstance

def physicalSymbol (i : (originalNativeAtlas S).Chart) (z : NativeE 4) (ξ : NativeE 4 →L[ℝ] ℝ) :
    NativeE 12 →L[ℝ] NativeE 12 :=
  (originalPhysicalSource S hS i z).comp
    ((nativeAdjointFirstJet (V := OriginalNativeColour S) (originalNativeMetric S hS) i z).comp
      ((ContinuousLinearMap.smulRightL ℝ (NativeE 4)
        (AdjointModel × NativeAlternating 4 2 AdjointModel) ξ).comp
          (originalPhysicalTargetInverse S hS i z)))

 theorem physical_symbol (i : (originalNativeAtlas S).Chart) (z : NativeE 4)
    (hz : z ∈ (originalNativeAtlas S).domain i) (ξ : NativeE 4 →L[ℝ] ℝ) :
    physicalSymbol S hS i z ξ = SignedPrincipalSymbol.signedAdjoint (RetainedHodge.sign S i z)
      (fun j => ξ (actualTangentFrame (originalNativeMetric S hS) i z j)) := by
  letI : FiniteDimensional ℝ AdjointModel := (originalNativeAdjoint S).finiteDimensional i
  have he : (actualTangentBasis (originalNativeMetric S hS) i z : Fin 4 → NativeE 4) =
      actualTangentFrame (originalNativeMetric S hS) i z := by
    funext j
    erw [actualTangentBasis_on (originalNativeMetric S hS) i z hz,metricUnitBasis_apply,
      actualTangentFrame_on (originalNativeMetric S hS) i z hz]
  ext w : 1
  change NormalizedChartDensity.half (originalNativeMetric S hS) i z •
    actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i z
      (nativeAdjointFirstJet (V := OriginalNativeColour S) (originalNativeMetric S hS) i z
        (ξ.smulRight (NormalizedChartDensity.inverseHalf (originalNativeMetric S hS) i z •
          originalTargetInverse S hS i z w))) = _
  apply SignedPhysicalSymbol.physical_rankOne (RetainedHodge.sign S i z) (RetainedHodge.sign_square S i z)
    (actualTangentFrame (originalNativeMetric S hS) i z)
    (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i)
    (actualSourceFrame (originalNativeMetric S hS) (originalNativeAdjoint S) i z).toContinuousLinearMap
    (originalTargetInverse S hS i z)
    (nativeAdjointFirstJet (V := OriginalNativeColour S) (originalNativeMetric S hS) i z)
  · intro p
    exact ProductSymbol.sourceFrame_components ((originalNativeAtlas S).domain i)
      ((originalNativeMetric S hS).tensor i) ((originalNativeMetric S hS).symmetric i)
      ((originalNativeMetric S hS).positive i) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S) (originalNativeAdjoint S) i)
      z hz p
  · intro p
    rfl
  · intro p
    have h : actualTwoFormFrameCoefficient (originalTargetInverse S hS i z p).2
        (actualTangentBasis (originalNativeMetric S hS) i z) =
        SignedSelfDual.coefficients (RetainedHodge.sign S i z)
          (((normalizedTargetComponents
            (Geometry.GG37.nativeColour (originalNativeAtlas S) (OriginalNativeColour S)
              (originalNativeAdjoint S) i)).symm p).2) :=
      (originalTwoFormFrame S hS i z).apply_symm_apply _
    rw [he] at h
    exact h
  · intro η p k
    exact nativeAdjointFirstJet_rankOne (V := OriginalNativeColour S)
      (originalNativeMetric S hS) i z η p
      (fun _ => actualTangentFrame (originalNativeMetric S hS) i z k)
  · exact NormalizedChartDensity.half_mul_inverse (originalNativeMetric S hS) i z hz

 theorem frame_frequency_ne_zero (i : (originalNativeAtlas S).Chart) (z : NativeE 4)
    (hz : z ∈ (originalNativeAtlas S).domain i) (ξ : NativeE 4) (hξ : ξ ≠ 0) :
    (fun j => P046Physical.frequencyCovector ξ (actualTangentFrame (originalNativeMetric S hS) i z j)) ≠ 0 := by
  have he : (actualTangentBasis (originalNativeMetric S hS) i z : Fin 4 → NativeE 4) =
      actualTangentFrame (originalNativeMetric S hS) i z := by
    funext j
    erw [actualTangentBasis_on (originalNativeMetric S hS) i z hz,metricUnitBasis_apply,
      actualTangentFrame_on (originalNativeMetric S hS) i z hz]
  have hp := P046.ExteriorSymbol.frameCovectorSquare_pos (ι := Fin 4) (E := NativeE 4)
    (actualTangentBasis (originalNativeMetric S hS) i z)
    (P046Physical.frequencyCovector ξ) (P046Physical.frequencyCovector_ne_zero ξ hξ)
  change 0 < ∑ j : Fin 4, (P046Physical.frequencyCovector ξ
    (actualTangentBasis (originalNativeMetric S hS) i z j)) ^ 2 at hp
  simp_rw [congrFun he] at hp
  intro h
  have hzero (j : Fin 4) := congrFun h j
  simp only [Pi.zero_apply] at hzero
  simp only [hzero,zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero,lt_self_iff_false] at hp

def realLeading (i : (originalNativeAtlas S).Chart) :=
  NativeNormalizedCoefficients.realLeading (originalNativeMetric S hS) i
    (originalPhysicalSource S hS i) (originalPhysicalTargetInverse S hS i)

 theorem realLeading_symbol (i : (originalNativeAtlas S).Chart) (z ξ : NativeE 4) :
    (∑ j : Fin 4, ξ j • realLeading S hS i j z) =
      clmMatrix (physicalSymbol S hS i z (P046Physical.frequencyCovector ξ)) := by
  apply Matrix.toEuclideanLin.injective
  ext w : 1
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    realLeading,NativeNormalizedCoefficients.realLeading,clmMatrix_action]
  have h := P038.PrincipalCoordinateAlgebra.contracted_coordinates
    (originalPhysicalSource S hS i z)
    (nativeAdjointFirstJet (V := OriginalNativeColour S) (originalNativeMetric S hS) i z)
    (originalPhysicalTargetInverse S hS i z) (P046Physical.frequencyCovector ξ) w
  simp only [P046Physical.frequencyCovector_basis] at h
  exact h

def complexLeading (i : (originalNativeAtlas S).Chart) (j : Fin 4) (z : NativeE 4) : Mat 12 :=
  complexifyMatrix (realLeading S hS i j z)

 theorem p1dag_readback (i : (originalNativeAtlas S).Chart) (z ξ : NativeE 4) :
    p1dag (complexLeading S hS i) z ξ = fourierFactor • complexifyMatrix
      (clmMatrix (physicalSymbol S hS i z (P046Physical.frequencyCovector ξ))) := by
  rw [← realLeading_symbol S hS i z ξ]
  change fourierFactor • (∑ j, (ξ j : ℂ) • complexifyMatrix (realLeading S hS i j z)) = _
  congr 1
  change _ = complexifyCLM (∑ j, ξ j • realLeading S hS i j z)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (complexify_real_smul (ξ j) _).symm

 theorem p1dag_isUnit (i : (originalNativeAtlas S).Chart) (z : NativeE 4)
    (hz : z ∈ (originalNativeAtlas S).domain i) (ξ : NativeE 4) (hξ : ξ ≠ 0) :
    IsUnit (p1dag (complexLeading S hS i) z ξ) := by
  rw [p1dag_readback,physical_symbol S hS i z hz]
  exact SignedPrincipalSymbol.signed_fourier_isUnit (RetainedHodge.sign S i z)
    (RetainedHodge.sign_square S i z) _ (frame_frequency_ne_zero S hS i z hz ξ hξ)

 theorem principal_det (i : (originalNativeAtlas S).Chart) (z : NativeE 4)
    (hz : z ∈ (originalNativeAtlas S).domain i) (ξ : NativeE 4) (hξ : ξ ≠ 0) :
    IsUnit (p1dag (complexLeading S hS i) z ξ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (p1dag_isUnit S hS i z hz ξ hξ)

 theorem physicalSymbol_norm_sq (i : (originalNativeAtlas S).Chart) (z : NativeE 4)
    (hz : z ∈ (originalNativeAtlas S).domain i) (ξ : NativeE 4 →L[ℝ] ℝ) (v : NativeE 12) :
    ‖physicalSymbol S hS i z ξ v‖^2 =
      covectorSquare (fun j => ξ (actualTangentFrame (originalNativeMetric S hS) i z j)) * ‖v‖^2 := by
  rw [physical_symbol S hS i z hz]
  exact SignedPrincipalSymbol.signedAdjoint_norm_sq _ (RetainedHodge.sign_square S i z) _ v

#print axioms physical_symbol
#print axioms principal_det
#print axioms physicalSymbol_norm_sq
end P053.RetainedPrincipalSymbol
