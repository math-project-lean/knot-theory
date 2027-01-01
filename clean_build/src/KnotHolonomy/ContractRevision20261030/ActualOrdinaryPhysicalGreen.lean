import KnotHolonomy.ContractRevision20261030.ActualOrdinaryMaximalTranspose
import KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenCurrent
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryPhysicalTests

set_option synthInstance.maxHeartbeats 1000000

set_option maxHeartbeats 8000000

/-! Ordinary-coordinate transport of the actual two-maximal Green
identity to the original physical measure.  Only the original compact
scalar test is transported; no smoothness of either maximal field is input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryPhysicalGreen
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeFredholm NativeFixedChartTensorAssembly
open NativeAdjointChartIsometry NativeMetricCoordinates
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualNormalFullSourcePairing ActualOrdinaryCovariantModel
open ActualOrdinaryTransposePairings ActualOrdinaryEndFrame ActualOrdinaryPhysicalTests SmoothPartialChartTest
open ActualNormalTransposeScalarFlux ActualNormalTransposePairingOperators ActualNormalTransposeH1Tests
open ActualPhysicalTransposeJetMatrix
open ActualBoundarySuspensionPhysicalTime ActualBoundarySuspensionPhysicalPairing
open ActualBoundarySuspensionNormalTimeReadout ActualOrdinaryRankTwoGreen
open KnotHolonomy.ContractRevision20261030.ActualOrdinaryMaximalTranspose
open KnotHolonomy.ContractRevision20261030.ActualBoundaryPhysicalGreenCurrent

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

theorem actualOrdinaryScalarTest_patch
    (q : ASDGeometry.Complement S.completion) (U : Set (Model 4))
    (hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (f : ASDGeometry.Complement S.completion → ℝ)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (extChartAt (𝓡 4) q).symm '' U) :
    ContDiff ℝ ∞ (actualOrdinaryScalarTest S q f) ∧
      HasCompactSupport (actualOrdinaryScalarTest S q f) ∧
      tsupport (actualOrdinaryScalarTest S q f) ⊆ U := by
  have hsbase : tsupport f ⊆ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber S.bundle) q := by
    rintro x hx
    obtain ⟨z,hz,rfl⟩ := hs hx
    exact nativeTensorChartBase_inverse_mem AdjointModel q z (hUc hz)
  obtain ⟨ht,hct,_⟩ := actualOrdinaryScalarTest_properties S q f hf hc hsbase
  refine ⟨ht,hct,?_⟩
  let e := (chartAt (Model 4) q).symm
  have hse : tsupport f ⊆ e.target := by
    intro x hx
    simpa only [e,OpenPartialHomeomorph.symm_target,extChartAt_source] using (hsbase hx).1
  intro z hz
  obtain ⟨x,hx,rfl⟩ := partialChartTest_tsupport_subset e f hc hse hz
  obtain ⟨y,hy,hxy⟩ := hs hx
  change extChartAt (𝓡 4) q x ∈ U
  rw [← hxy,(extChartAt (𝓡 4) q).right_inv (hUc hy).1]
  exact hy

variable (hS : S.GeometryConditions) (circle0 : Circle) (side : Bool)
  (anchor : physicalEndOpen S.completion side)

theorem actualOrdinaryModel_endFrame_inner
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (A T : CovariantTensor S.bundle 1) (i r : Fin 4) :
    inner ℝ
      (actualOrdinaryModelTensor S q A z (fun _ => actualOrdinaryEndFrame S circle0 side anchor q z i))
      (actualOrdinaryModelTensor S q T z (fun _ => actualOrdinaryEndFrame S circle0 side anchor q z r)) =
      inner ℝ
        (A ((extChartAt (𝓡 4) q).symm z)
          (fun _ => actualParallelEndFrame S.completion nu circle0 side anchor i ((extChartAt (𝓡 4) q).symm z)))
        (T ((extChartAt (𝓡 4) q).symm z)
          (fun _ => actualParallelEndFrame S.completion nu circle0 side anchor r ((extChartAt (𝓡 4) q).symm z))) := by
  rw [actualOrdinaryModelTensor,actualOrdinaryModelTensor,
    actualOrdinaryEndFrame_tensor_isometry S circle0 side anchor q z hz A (fun _ => i),
    actualOrdinaryEndFrame_tensor_isometry S circle0 side anchor q z hz T (fun _ => r),
    LinearIsometryEquiv.inner_map_map]

theorem actualOrdinaryScalarTest_end_derivative
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ (extChartAt (𝓡 4) q).target)
    (f : ASDGeometry.Complement S.completion → ℝ)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) f ((extChartAt (𝓡 4) q).symm z)) (d : Fin 4) :
    (∑ a : Fin 4, actualOrdinaryEndFrame S circle0 side anchor q z d a *
      fderiv ℝ (actualOrdinaryScalarTest S q f) z (EuclideanSpace.basisFun (Fin 4) ℝ a)) =
      mvfderiv (𝓡 4) f ((extChartAt (𝓡 4) q).symm z)
        (actualParallelEndFrame S.completion nu circle0 side anchor d ((extChartAt (𝓡 4) q).symm z)) := by
  conv_rhs => rw [vector_eq_chartFrame_sum q
    (actualParallelEndFrame S.completion nu circle0 side anchor d) z hz]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [actualOrdinaryScalarTest_fderiv S q f z hz hf a]
  rfl

theorem actualOrdinaryModelTensor_sub_smul
    (q : ASDGeometry.Complement S.completion) (A B : CovariantTensor S.bundle 1)
    (c : ℝ) (z : Model 4) :
    actualOrdinaryModelTensor S q (A-c•B) z =
      actualOrdinaryModelTensor S q A z-c•actualOrdinaryModelTensor S q B z := by
  apply ContinuousMultilinearMap.ext
  intro v
  let x := (extChartAt (𝓡 4) q).symm z
  let t := (trivializationAt AdjointModel (Fiber S.bundle) q).continuousLinearMapAt ℝ x
  let w := fun j : Fin 1 => (trivializationAt (Model 4) (TangentSpace (𝓡 4)) q).symmL ℝ x (v j)
  change t ((A x-c•B x) w) = t (A x w)-c•t (B x w)
  rw [ContinuousMultilinearMap.sub_apply,ContinuousMultilinearMap.smul_apply,map_sub,map_smul]

include hS in
theorem actualOrdinaryValuePairing_physical
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (u : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi : ℝ → ℝ)
    (F : CovariantTensor S.bundle 1) :
    actualOrdinaryValuePairingOperator S circle0 side anchor q (actualOrdinaryModelTensor S q F) z
      (actualOrdinaryModelTensor S q
        (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi) z) =
      ordinaryVolumeDensity S.metricData.metric q z *
        actualBoundarySuspensionMetricPairing S circle0 side anchor u chi F ((extChartAt (𝓡 4) q).symm z) := by
  rw [actualOrdinaryValuePairingOperator_apply,
    actualBoundarySuspensionMetricPairing_originalFiber S hS circle0 side anchor u chi F _ hztail]
  dsimp only
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [actualOrdinaryModel_endFrame_inner S circle0 side anchor q z hz]
  exact real_inner_comm _ _

theorem actualOrdinaryJetPairing_derivative_physical
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (u v : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi psi : ℝ → ℝ)
    (f : ASDGeometry.Complement S.completion → ℝ)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) f ((extChartAt (𝓡 4) q).symm z)) :
    actualOrdinaryJetPairingOperator S circle0 side anchor q
      (actualOrdinaryModelTensor S q
        (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)) z
      (actualCoordinateDerivativeTensor
        (fun a => fderiv ℝ (actualOrdinaryScalarTest S q f) z (EuclideanSpace.basisFun (Fin 4) ℝ a))
        (actualOrdinaryModelTensor S q
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor v psi) z)) =
      ordinaryVolumeDensity S.metricData.metric q z *
        actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi psi f ((extChartAt (𝓡 4) q).symm z) := by
  rw [actualOrdinaryJetPairingOperator_apply]
  dsimp only [actualBoundaryPhysicalGreenCurrent]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro i _
  rw [actualCoordinateDerivativeTensor_apply,real_inner_smul_right,
    actualOrdinaryScalarTest_end_derivative S circle0 side anchor q z hz.1 f hf d,
    actualOrdinaryModel_endFrame_inner S circle0 side anchor q z hz]
  ring

include hS in
theorem actualOrdinaryJetPairing_transpose_physical
    (q : ASDGeometry.Complement S.completion) (z : Model 4)
    (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (u v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ))
    (chi psi psiTime : ℝ → ℝ) (D : NormalTwoTensor)
    (hR : ∀ i : Fin 4,
      let L := actualOrdinaryEndFrame S circle0 side anchor q z;
      -(∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
        D ![L d,L r]) =
        actualOrdinaryModelTensor S q (actualPhysicalFullSourceEncoding S circle0 side anchor v y psi psiTime)
          z (fun _ => L i) -
        (2 : ℝ) • actualOrdinaryModelTensor S q
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor v psiTime)
            z (fun _ => L i)) :
    actualOrdinaryJetPairingOperator S circle0 side anchor q
      (actualOrdinaryModelTensor S q
        (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)) z D =
      -(ordinaryVolumeDensity S.metricData.metric q z *
        actualBoundarySuspensionMetricPairing S circle0 side anchor u chi
          (actualPhysicalTransposeSourceEncoding S circle0 side anchor v y psi psiTime)
          ((extChartAt (𝓡 4) q).symm z)) := by
  let A := actualOrdinaryModelTensor S q
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
  let R := actualPhysicalTransposeSourceEncoding S circle0 side anchor v y psi psiTime
  let L := actualOrdinaryEndFrame S circle0 side anchor q z
  have hmodel : actualOrdinaryModelTensor S q R z =
      actualOrdinaryModelTensor S q (actualPhysicalFullSourceEncoding S circle0 side anchor v y psi psiTime) z -
        (2 : ℝ) • actualOrdinaryModelTensor S q
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor v psiTime) z :=
    actualOrdinaryModelTensor_sub_smul S q _ _ (2 : ℝ) z
  have hr (i : Fin 4) :
      -(∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
        D ![L d,L r]) = actualOrdinaryModelTensor S q R z (fun _ => L i) := by
    rw [hmodel,ContinuousMultilinearMap.sub_apply,ContinuousMultilinearMap.smul_apply]
    exact hR i
  have hp := actualFiniteTransposeRows_pairing (actualPhysicalCoulombCoefficient (if side then 1 else -1))
    (fun i => A z (fun _ => L i)) (fun i => actualOrdinaryModelTensor S q R z (fun _ => L i))
    (fun d r => D ![L d,L r]) hr
  have he : -(actualOrdinaryJetPairingOperator S circle0 side anchor q A z D) =
      actualOrdinaryValuePairingOperator S circle0 side anchor q (actualOrdinaryModelTensor S q R) z (A z) := by
    rw [actualOrdinaryJetPairingOperator_apply,actualOrdinaryValuePairingOperator_apply]
    dsimp only
    rw [← mul_neg,hp]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact real_inner_comm _ _
  have hv := actualOrdinaryValuePairing_physical S hS circle0 side anchor q z hz hztail u chi R
  change actualOrdinaryJetPairingOperator S circle0 side anchor q A z D = _
  rw [← hv]
  linarith only [he]

include hS in
/-- The existing physical chart transport with an AE dictionary, as
required for the actual covariant weak tensor. -/
theorem actualOrdinaryChart_pairing_transport_ae
    (q : ASDGeometry.Complement S.completion)
    (F : ASDGeometry.Complement S.completion → ℝ) (H : Model 4 → ℝ)
    (hF0 : ∀ x, x ∉ (extChartAt (𝓡 4) q).source → F x=0)
    (hH0 : ∀ z, z ∉ (extChartAt (𝓡 4) q).target → H z=0)
    (heq : ∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ (extChartAt (𝓡 4) q).target →
      ordinaryVolumeDensity S.metricData.metric q z * F ((extChartAt (𝓡 4) q).symm z) = H z)
    (hi : Integrable H) :
    Integrable F S.measure ∧ (∫ x, F x ∂S.measure) = ∫ z, H z := by
  classical
  let W : Model 4 → ℝ := fun z => if z ∈ (extChartAt (𝓡 4) q).target then
    ordinaryVolumeDensity S.metricData.metric q z * F ((extChartAt (𝓡 4) q).symm z) else 0
  have hWH : W =ᵐ[(volume : Measure (Model 4))] H := by
    filter_upwards [heq] with z hz
    by_cases hzt : z ∈ (extChartAt (𝓡 4) q).target
    · simpa only [W,if_pos hzt] using hz hzt
    · simp only [W,if_neg hzt,hH0 z hzt]
  have ht := actualOrdinaryChart_compact_pairing_transport S.completion S.metricData.metric S.measure
    hS.volume q F W hF0 (fun z hz => by simp only [W,if_neg hz])
    (fun z hz => by simp only [W,if_pos hz]; rfl) (hi.congr hWH.symm)
  exact ⟨ht.1,ht.2.trans (integral_congr_ae hWH)⟩

/-- The geometry is fixed before either original maximal pair.  The
only scalar localization is the same physical smooth compact test.  The
same compact time cutoff is sufficient for the final boundary pairing
identity, and avoids any additional mixed-cutoff integrability theory. -/
theorem exists_actualOrdinaryTwoMaximal_physicalGreen
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ U : Set (Model 4), IsOpen U ∧ extChartAt (𝓡 4) q q ∈ U ∧
      U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) ∧
      ∀ (u w v y : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
        (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
        (u,w) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        (v,y) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport chi ⊆ Ioi (1 : ℝ) →
        ∀ (f : ASDGeometry.Complement S.completion → ℝ),
          ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f → HasCompactSupport f →
          tsupport f ⊆ (extChartAt (𝓡 4) q).symm '' U →
          Integrable (fun x => f x *
            actualBoundaryPhysicalGreenDifference S circle0 side anchor u w v y chi chiTime chi chiTime x)
            S.measure ∧
          Integrable (actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi f) S.measure ∧
          (∫ x, f x *
            actualBoundaryPhysicalGreenDifference S circle0 side anchor u w v y chi chiTime chi chiTime x
              ∂S.measure) =
            -(∫ x, actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi f x ∂S.measure) := by
  obtain ⟨U,hU,hqU,hUc,hUtail,hsecond⟩ :=
    exists_actualOrdinaryTwoMaximal_h1 S hS circle0 side anchor q hqtail
  refine ⟨U,hU,hqU,hUc,hUtail,?_⟩
  intro u w v y chi chiTime hchi hchiTime hcchi huw hvy hschi f hf hcf hsf
  obtain ⟨D,hD,hdata,hfull,hrows,htests⟩ :=
    hsecond v y chi chiTime hchi hchiTime hcchi hvy hschi
  let eta := actualOrdinaryScalarTest S q f
  obtain ⟨heta,hceta,hseta⟩ := actualOrdinaryScalarTest_patch S q U hUc f hf hcf hsf
  let A := actualOrdinaryModelTensor S q
    (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chi)
  let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor v chi
  let B := actualOrdinaryModelTensor S q T
  let G := actualOrdinaryModelTensor S q
    (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
  let J := actualOrdinaryJetPairingOperator S circle0 side anchor q A
  let V := actualOrdinaryValuePairingOperator S circle0 side anchor q G
  let Hvalue : Model 4 → ℝ := fun z => V z (eta z • B z)
  let Hcov : Model 4 → ℝ := fun z => J z (eta z • D z)
  let Hcurrent : Model 4 → ℝ := fun z => J z (actualCoordinateDerivativeTensor
    (fun a => fderiv ℝ eta z (EuclideanSpace.basisFun (Fin 4) ℝ a)) (B z))
  have hh := htests u w chi chiTime hchi hchiTime hcchi huw hschi eta heta hceta hseta
  have hivalue : Integrable Hvalue := hh.1
  have hcut (z : Model 4) : J z (actualNormalCovariantCutoffTensor eta B D z) =
      Hcov z+Hcurrent z := by
    rw [actualNormalCovariantCutoffTensor,map_add]
  have hicut : Integrable (fun z => Hcov z+Hcurrent z) :=
    hh.2.1.congr (ae_of_all _ hcut)
  have hmodel : (∫ z, Hvalue z+(Hcov z+Hcurrent z)) = 0 := by
    have he := hh.2.2
    change (∫ z, J z (actualNormalCovariantCutoffTensor eta B D z)) = -(∫ z, Hvalue z) at he
    rw [show (fun z => J z (actualNormalCovariantCutoffTensor eta B D z)) =
      (fun z => Hcov z+Hcurrent z) from funext hcut] at he
    rw [integral_add hivalue hicut]
    linarith only [he]
  have hmodel0 (z : Model 4) (hz : z ∉ tsupport eta) :
      Hvalue z=0 ∧ Hcov z=0 ∧ Hcurrent z=0 := by
    have he : eta z=0 := image_eq_zero_of_notMem_tsupport hz
    refine ⟨?_,?_,?_⟩
    · simp only [Hvalue,he,zero_smul,map_zero]
    · simp only [Hcov,he,zero_smul,map_zero]
    · dsimp only [Hcurrent,J]
      rw [actualOrdinaryJetPairingOperator_apply]
      simp only [actualCoordinateDerivativeTensor_apply,fderiv_of_notMem_tsupport ℝ hz,
        ContinuousLinearMap.zero_apply,mul_zero,Finset.sum_const_zero,zero_smul,
        inner_zero_right]
  have hsourceSupport : tsupport f ⊆ (extChartAt (𝓡 4) q).source := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := hsf hx
    exact (extChartAt (𝓡 4) q).map_target (hUc hz).1
  have houtf (z : Model 4) (hzt : z ∈ (extChartAt (𝓡 4) q).target) (hzU : z ∉ U) :
      (extChartAt (𝓡 4) q).symm z ∉ tsupport f := by
    intro hx
    obtain ⟨b,hb,he⟩ := hsf hx
    have he' := congrArg (extChartAt (𝓡 4) q) he
    rw [(extChartAt (𝓡 4) q).right_inv (hUc hb).1,
      (extChartAt (𝓡 4) q).right_inv hzt] at he'
    exact hzU (he' ▸ hb)
  let F : ASDGeometry.Complement S.completion → ℝ := fun x => f x *
    actualBoundaryPhysicalGreenDifference S circle0 side anchor u w v y chi chiTime chi chiTime x
  let C := actualBoundaryPhysicalGreenCurrent S circle0 side anchor u v chi chi f
  have hF0 (x) (hx : x ∉ (extChartAt (𝓡 4) q).source) : F x=0 := by
    dsimp only [F]
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsourceSupport h)),zero_mul]
  have hC0 (x) (hx : x ∉ (extChartAt (𝓡 4) q).source) : C x=0 :=
    actualBoundaryPhysicalGreenCurrent_zero_off_support S circle0 side anchor u v chi chi f x
      (fun h => hx (hsourceSupport h))
  have hH0 (z) (hz : z ∉ (extChartAt (𝓡 4) q).target) : Hvalue z+(Hcov z+Hcurrent z)=0 := by
    obtain ⟨h1,h2,h3⟩ := hmodel0 z (fun h => hz (hUc (hseta h)).1)
    rw [h1,h2,h3,zero_add,zero_add]
  have hFdict : ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ (extChartAt (𝓡 4) q).target →
        ordinaryVolumeDensity S.metricData.metric q z * F ((extChartAt (𝓡 4) q).symm z) =
          Hvalue z+Hcov z := by
    filter_upwards [hrows] with z hr hzt
    by_cases hzU : z ∈ U
    · have he : eta z = f ((extChartAt (𝓡 4) q).symm z) := actualOrdinaryScalarTest_eq S q f z hzt
      have hv : Hvalue z = eta z * (ordinaryVolumeDensity S.metricData.metric q z *
          actualBoundarySuspensionMetricPairing S circle0 side anchor v chi
            (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
            ((extChartAt (𝓡 4) q).symm z)) := by
        dsimp only [Hvalue,V,B,G,T]
        rw [map_smul,smul_eq_mul,
          actualOrdinaryValuePairing_physical S hS circle0 side anchor q z (hUc hzU) (hUtail z hzU)]
      have hd : Hcov z = eta z * -(ordinaryVolumeDensity S.metricData.metric q z *
          actualBoundarySuspensionMetricPairing S circle0 side anchor u chi
            (actualPhysicalTransposeSourceEncoding S circle0 side anchor v y chi chiTime)
            ((extChartAt (𝓡 4) q).symm z)) := by
        dsimp only [Hcov,J,A]
        rw [map_smul,smul_eq_mul,
          actualOrdinaryJetPairing_transpose_physical S hS circle0 side anchor q z
            (hUc hzU) (hUtail z hzU) u v y chi chi chiTime (D z) (hr hzU)]
      rw [hv,hd,he]
      dsimp only [F,actualBoundaryPhysicalGreenDifference]
      ring
    · obtain ⟨h1,h2,_⟩ := hmodel0 z (fun h => hzU (hseta h))
      dsimp only [F]
      rw [image_eq_zero_of_notMem_tsupport (houtf z hzt hzU),zero_mul,mul_zero,h1,h2,zero_add]
  have hCdict : ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ (extChartAt (𝓡 4) q).target →
        ordinaryVolumeDensity S.metricData.metric q z * C ((extChartAt (𝓡 4) q).symm z) = Hcurrent z := by
    filter_upwards [] with z hzt
    by_cases hzU : z ∈ U
    · exact (actualOrdinaryJetPairing_derivative_physical S circle0 side anchor q z
        (hUc hzU) u v chi chi f (hf.mdifferentiable (by simp) _)).symm
    · have hz0 := (hmodel0 z (fun h => hzU (hseta h))).2.2
      dsimp only [C]
      rw [actualBoundaryPhysicalGreenCurrent_zero_off_support S circle0 side anchor u v chi chi f
        _ (houtf z hzt hzU),mul_zero,hz0]
  have hdict : ∀ᵐ z ∂(volume : Measure (Model 4)),
      z ∈ (extChartAt (𝓡 4) q).target →
        ordinaryVolumeDensity S.metricData.metric q z *
          (F ((extChartAt (𝓡 4) q).symm z)+C ((extChartAt (𝓡 4) q).symm z)) =
            Hvalue z+(Hcov z+Hcurrent z) := by
    filter_upwards [hFdict,hCdict] with z hzF hzC hzt
    rw [mul_add,hzF hzt,hzC hzt]
    ring
  obtain ⟨hi,hint⟩ := actualOrdinaryChart_pairing_transport_ae S hS q (fun x => F x+C x)
    (fun z => Hvalue z+(Hcov z+Hcurrent z))
    (fun x hx => by rw [hF0 x hx,hC0 x hx,zero_add]) hH0 hdict (hivalue.add hicut)
  have hpairs := actualBoundarySuspension_physical_pairings S hS circle0 side anchor
    u w v y chi chiTime hchi hchiTime hcchi hschi
  obtain ⟨Bf,hBf⟩ := hcf.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hfb (x : ASDGeometry.Complement S.completion) : ‖f x‖ ≤ max Bf 0 := by
    by_cases hx : x ∈ tsupport f
    · exact (hBf x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
      exact le_max_right _ _
  have hFi : Integrable F S.measure := (hpairs.1.sub hpairs.2.1).bdd_mul
    hf.continuous.aestronglyMeasurable (ae_of_all _ hfb)
  have hCi : Integrable C S.measure := (hi.sub hFi).congr
    (ae_of_all _ (fun x => by change F x+C x-F x=C x; ring))
  refine ⟨hFi,hCi,?_⟩
  have hz := hint.trans hmodel
  rw [integral_add hFi hCi] at hz
  linarith only [hz]

#print axioms actualOrdinaryScalarTest_patch
#print axioms actualOrdinaryModel_endFrame_inner
#print axioms actualOrdinaryScalarTest_end_derivative
#print axioms actualOrdinaryValuePairing_physical
#print axioms actualOrdinaryJetPairing_derivative_physical
#print axioms actualOrdinaryJetPairing_transpose_physical
#print axioms actualOrdinaryChart_pairing_transport_ae
#print axioms exists_actualOrdinaryTwoMaximal_physicalGreen
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryPhysicalGreen
end
