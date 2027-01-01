import KnotHolonomy.ContractRevision20261029.ActualOrdinaryCovariantMaximalWeak
import KnotHolonomy.ContractRevision20261029.ActualOrdinarySuspensionModelL2
import KnotHolonomy.ContractRevision20261029.ActualOrdinaryTransposeH1Tests
import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionOrdinaryTimeD
import KnotHolonomy.ContractRevision20261029.ActualBoundarySuspensionTransposeSource

set_option maxHeartbeats 8000000

set_option synthInstance.maxHeartbeats 1000000

/-! The literal original ordinary maximal graph supplies the scalar weak
premise of the existing prescribed H1 receiver.  The second test tensor
and its covariant D are supplied by the original second maximal pair.
No scalar weak equation, H1 regularity, or new source is a contract input. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter MeasureTheory
open scoped Topology ContDiff Manifold BigOperators Matrix InnerProductSpace LinearPMap

namespace KnotHolonomy.ContractRevision20261030.ActualOrdinaryMaximalTranspose
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.SingularAnalysis SU2OneForm FixedCone SU2HilbertTrace
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeEndParameterGeometry NativeFirstJetCurvature NativeFredholm
open NativeFixedChartTensorAssembly NativeAdjointChartIsometry NativeModelTensorCoefficients
open KnotHolonomy.ContractRevision20261021.ActualProductEndParallelTime
open KnotHolonomy.ContractRevision20261029
open ActualSupportedEndSuspension ActualNormalFullSourcePairing
open ActualOrdinaryCovariantModel ActualOrdinaryTransposePairings
open KnotHolonomy.ContractRevision20261030.ActualOrdinaryPhysicalTransposeModel
open ActualOrdinaryCovariantMaximalWeak ActualOrdinarySuspensionModelL2 ActualOrdinaryTransposeH1Tests
open ActualNormalTransposeScalarFlux ActualNormalTransposePairingOperators ActualNormalTransposeH1Tests
open ActualFiniteCovariantTensorTests ActualWeakFluxPrescribedTests ActualWeakFluxH1Tests
open ActualOrdinaryWeakGreenData ActualOrdinaryEndFrame ActualMaximalOrdinaryFullSource
open ActualBoundarySuspensionOrdinaryTimeD
open ActualOrdinaryPhysicalTensorInverse ActualOrdinaryFourRowsFullSource
open ActualBoundarySuspensionTransposeSource ActualPhysicalTransposeJetMatrix

local instance tensorNormedAddCommGroup (p : ℕ) :
    NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance tensorNormedSpace (p : ℕ) :
    NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

/-- Only the direction needed by the existing H1 receiver.  Constant
tensor tests turn the actual smooth covariant equation into its four
scalar flux equations, retaining the entire lower operator. -/
theorem actualFiniteCovariantSmoothWeak_scalar
    (U : Set (Model 4))
    (L : Model 4 → NormalOneTensor →L[ℝ] NormalTwoTensor)
    (J : Model 4 → NormalTwoTensor →L[ℝ] ℝ)
    (V : Model 4 → NormalOneTensor →L[ℝ] ℝ)
    (hflux : ∀ E a, LocallyL2 U (fun z => actualTensorPrincipalFlux (J z) E a))
    (hlower : ∀ E, LocallyL2 U (fun z => J z (L z E)))
    (hvalue : ∀ E, LocallyL2 U (fun z => V z E))
    (hweak : ∀ (T : Model 4 → NormalOneTensor), ContDiff ℝ ∞ T →
      HasCompactSupport T → tsupport T ⊆ U →
      (∫ z, -J z ((fderiv ℝ T z).uncurryLeft+L z (T z))) = ∫ z, V z (T z))
    (E : NormalOneTensor) (test : Model 4 → ℝ) (ht : ContDiff ℝ ∞ test)
    (hc : HasCompactSupport test) (hs : tsupport test ⊆ U) :
    (∫ z, (V z E+J z (L z E))*test z) =
      -(∑ a : Fin 4, ∫ z, actualTensorPrincipalFlux (J z) E a*
        fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a)) := by
  let T : Model 4 → NormalOneTensor := fun z => test z • E
  have hTt : tsupport T ⊆ tsupport test := tsupport_smul_subset_left test (fun _ => E)
  have hTc : HasCompactSupport T := hc.smul_right
  have hw := hweak T (ht.smul contDiff_const) hTc (hTt.trans hs)
  let dt (a : Fin 4) (z : Model 4) := fderiv ℝ test z (EuclideanSpace.basisFun (Fin 4) ℝ a)
  have hi (a : Fin 4) : Integrable (fun z => actualTensorPrincipalFlux (J z) E a*dt a z) :=
    nativeLocalL2_testPairing_integrable U _ (hflux E a) (tsupport test) hc hs _
      (((ht.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
      (fun z hz => by dsimp only [dt]; rw [fderiv_of_notMem_tsupport ℝ hz]; rfl)
  have hl : Integrable (fun z => J z (L z E)*test z) :=
    nativeLocalL2_testPairing_integrable U _ (hlower E) (tsupport test) hc hs _
      ht.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hv : Integrable (fun z => V z E*test z) :=
    nativeLocalL2_testPairing_integrable U _ (hvalue E) (tsupport test) hc hs _
      ht.continuous.continuousOn (fun z hz => image_eq_zero_of_notMem_tsupport hz)
  have hjpoint : (fun z => -J z ((fderiv ℝ T z).uncurryLeft+L z (T z))) =
      fun z => -((∑ a : Fin 4, actualTensorPrincipalFlux (J z) E a*dt a z)+
        J z (L z E)*test z) := by
    funext z
    dsimp only [T]
    rw [actualScalarConstant_derivativeTensor E test z
      ((ht.differentiable (by simp)).differentiableAt),map_add,map_smul,map_smul,
      smul_eq_mul,actualTensorPrincipalFlux_sum]
    dsimp only [dt]
    ring
  have hvpoint : (fun z => V z (T z)) = fun z => V z E*test z := by
    funext z
    dsimp only [T]
    rw [map_smul,smul_eq_mul,mul_comm]
  rw [hjpoint,hvpoint,integral_neg,
    integral_add (integrable_finsetSum Finset.univ (fun a _ => hi a)) hl,
    integral_finsetSum Finset.univ (fun a _ => hi a)] at hw
  have he : (fun z => (V z E+J z (L z E))*test z) =
      fun z => V z E*test z+J z (L z E)*test z := by
    funext z
    ring
  rw [he,integral_add hv hl]
  dsimp only [dt] at hw
  linarith only [hw]

universe u
variable {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} disk nu omega) (hS : S.GeometryConditions)
local instance : FiberBundle AdjointModel (Fiber S.bundle) := S.adjoint.fiberBundle
local instance : VectorBundle ℝ AdjointModel (Fiber S.bundle) := S.adjoint.vectorBundle
local instance : ContMDiffVectorBundle ∞ AdjointModel (Fiber S.bundle) (𝓡 4) := S.adjoint.smoothBundle

include hS in
/-- The original physical transpose algebra applies to the SAME ordinary
point tensor.  Its genuine first-slot time contraction is known on the
coordinate basis, which determines the entire rank-one tensor. -/
theorem actualSignedOrdinary_transpose_source_at
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion)
    (u w : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ)
    (z : Model 4) (hz : z ∈ chartDomain AdjointModel (V := Fiber S.bundle) q)
    (hztail : (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side)
    (D : NormalTwoTensor)
    (hsource : actualSignedOrdinaryFullSourceAt S circle0 side anchor q u w chi chiTime z D)
    (htime : ∀ b : Fin 4,
      D ![actualOrdinaryEndFrame S circle0 side anchor q z 0,
        EuclideanSpace.basisFun (Fin 4) ℝ b] = actualOrdinaryOneValue S q
          (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime) b z)
    (i : Fin 4) :
    let L := actualOrdinaryEndFrame S circle0 side anchor q z;
    -(∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
      D ![L d,L r]) =
      actualOrdinaryModelTensor S q (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime)
        z (fun _ => L i) -
      (2 : ℝ) • actualOrdinaryModelTensor S q
        (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime)
          z (fun _ => L i) := by
  let x := (extChartAt (𝓡 4) q).symm z
  let e := fun j => actualParallelEndFrame S.completion nu circle0 side anchor j x
  let L := actualOrdinaryEndFrame S circle0 side anchor q z
  let iso := chartIsometry S.bundle S.adjoint q x hz.2
  have hframe (d r : Fin 4) :
      iso (actualOrdinaryPointTensor S q z D ![e d,e r]) = D ![L d,L r] := by
    have hh := actualOrdinaryEndFrame_tensor_isometry S circle0 side anchor q z hz
      (nativeFixedChartTensorAssembly AdjointModel (V := Fiber S.bundle) q (fun _ => D)) ![d,r]
    rw [nativeFixedChartTensorAssembly_model AdjointModel q (fun _ => D) _
      (nativeTensorChartBase_inverse_mem AdjointModel q z hz)] at hh
    have hL : (fun j : Fin 2 => L (![d,r] j)) = ![L d,L r] := by
      funext j
      fin_cases j <;> rfl
    have he : (fun j : Fin 2 => e (![d,r] j)) = ![e d,e r] := by
      funext j
      fin_cases j <;> rfl
    change D (fun j : Fin 2 => L (![d,r] j)) =
      iso (actualOrdinaryPointTensor S q z D (fun j : Fin 2 => e (![d,r] j))) at hh
    rw [hL, he] at hh
    exact hh.symm
  have hmodel (T : CovariantTensor S.bundle 1) (j : Fin 4) :
      actualOrdinaryModelTensor S q T z (fun _ => L j) = iso (T x (fun _ => e j)) :=
    actualOrdinaryEndFrame_tensor_isometry S circle0 side anchor q z hz T (fun _ => j)
  have hcons (v : Model 4) : Fin.cons (L 0) (fun _ : Fin 1 => v) = ![L 0,v] := by
    funext j
    fin_cases j <;> rfl
  have htimeTensor : D.curryLeft (L 0) = actualOrdinaryModelTensor S q
      (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime) z := by
    apply actualModelTensor_ext_basis
    intro index
    have hindex : index = fun _ => index 0 := by
      funext j
      fin_cases j
      rfl
    rw [hindex]
    simpa only [ContinuousMultilinearMap.curryLeft_apply, hcons, actualOrdinaryModelTensor_basis,
      actualOrdinaryOneValue] using htime (index 0)
  have htimeFrame : D ![L 0,L i] = actualOrdinaryModelTensor S q
      (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u chiTime)
        z (fun _ => L i) := by
    simpa only [ContinuousMultilinearMap.curryLeft_apply, hcons] using
      congrArg (fun T : NormalOneTensor => T (fun _ => L i)) htimeTensor
  have hp := actualPhysicalPointTensor_transpose_full_source S hS circle0 side anchor
    u w chi chiTime x hztail (actualOrdinaryPointTensor S q z D) hsource.1 hsource.2 i
  dsimp only at hp
  have hh := congrArg iso hp
  dsimp only
  calc
    -(∑ r : Fin 4, ∑ d : Fin 4,
        actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d • D ![L d,L r]) =
        -(∑ r : Fin 4, ∑ d : Fin 4,
          actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
            iso (actualOrdinaryPointTensor S q z D ![e d,e r])) := by
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro d _
      exact congrArg (fun v => actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d • v)
        (hframe d r).symm
    _ = iso (actualPhysicalFullSourceEncoding S circle0 side anchor u w chi chiTime x (fun _ => e i)) -
        (2 : ℝ) • iso (actualOrdinaryPointTensor S q z D ![e 0,e i]) := by
      simpa only [map_neg, map_sum, map_smul, map_sub] using hh
    _ = _ := by rw [hframe, htimeFrame, ← hmodel _ i]

/-- The patch is fixed before both maximal pairs and all cutoffs.  D is
the SAME second maximal covariant tensor, with its original full source
and time contraction.  The first maximal graph supplies every weak-test
premise internally, so no new analytic assumption is introduced. -/
theorem exists_actualOrdinaryTwoMaximal_h1
    (circle0 : Circle) (side : Bool) (anchor : physicalEndOpen S.completion side)
    (q : ASDGeometry.Complement S.completion) (hqtail : q ∈ actualPhysicalTailSet S side) :
    ∃ U : Set (Model 4), IsOpen U ∧ extChartAt (𝓡 4) q q ∈ U ∧
      U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q ∧
      (∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side) ∧
      ∀ (u₂ w₂ : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (psi psiTime : ℝ → ℝ),
        (∀ t, HasDerivAt psi (psiTime t) t) → Continuous psiTime → HasCompactSupport psi →
        (u₂,w₂) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
          (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
        tsupport psi ⊆ Ioi (1 : ℝ) →
        let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u₂ psi
        ∃ D : Model 4 → NormalTwoTensor,
          (∀ P : Set (Model 4), IsCompact P → P ⊆ U → MemLp D 2 (volume.restrict P)) ∧
          actualOrdinaryOneWeakGreenData S q U T D ∧
          (∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U →
            actualSignedOrdinaryFullSourceAt S circle0 side anchor q u₂ w₂ psi psiTime z (D z) ∧
            ∀ b : Fin 4, D z ![actualOrdinaryEndFrame S circle0 side anchor q z 0,
              EuclideanSpace.basisFun (Fin 4) ℝ b] = actualOrdinaryOneValue S q
                (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u₂ psiTime) b z) ∧
          (∀ᵐ z ∂(volume : Measure (Model 4)), z ∈ U → ∀ i : Fin 4,
            let L := actualOrdinaryEndFrame S circle0 side anchor q z;
            -(∑ r : Fin 4, ∑ d : Fin 4, actualPhysicalCoulombCoefficient (if side then 1 else -1) r i d •
              D z ![L d,L r]) =
              actualOrdinaryModelTensor S q
                (actualPhysicalFullSourceEncoding S circle0 side anchor u₂ w₂ psi psiTime) z (fun _ => L i) -
              (2 : ℝ) • actualOrdinaryModelTensor S q
                (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u₂ psiTime)
                  z (fun _ => L i)) ∧
          ∀ (u₁ w₁ : H (ASDGeometry.endKnot (K := K) side) (nu : ℝ)) (chi chiTime : ℝ → ℝ),
            (∀ t, HasDerivAt chi (chiTime t) t) → Continuous chiTime → HasCompactSupport chi →
            (u₁,w₁) ∈ (nativeClosedConeHessian _ (Nat.cast_pos.mpr hS.metric.1) circle0
              (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2)†.graph →
            tsupport chi ⊆ Ioi (1 : ℝ) →
            let A := actualOrdinaryModelTensor S q
              (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u₁ chi)
            let G := actualOrdinaryModelTensor S q (actualPhysicalFullSourceEncoding S circle0 side anchor u₁ w₁ chi chiTime)
            ∀ (eta : Model 4 → ℝ), ContDiff ℝ ∞ eta → HasCompactSupport eta → tsupport eta ⊆ U →
              Integrable (fun z => actualOrdinaryValuePairingOperator S circle0 side anchor q G z
                (eta z • actualOrdinaryModelTensor S q T z)) ∧
              Integrable (fun z => actualOrdinaryJetPairingOperator S circle0 side anchor q A z
                (actualNormalCovariantCutoffTensor eta (actualOrdinaryModelTensor S q T) D z)) ∧
              (∫ z, actualOrdinaryJetPairingOperator S circle0 side anchor q A z
                (actualNormalCovariantCutoffTensor eta (actualOrdinaryModelTensor S q T) D z)) =
                -(∫ z, actualOrdinaryValuePairingOperator S circle0 side anchor q G z
                  (eta z • actualOrdinaryModelTensor S q T z)) := by
  obtain ⟨V,hV,hqV,hVc,hVtail,hmax⟩ :=
    exists_actualOrdinaryCovariantMaximalWeak_integral S hS circle0 side anchor q hqtail
  obtain ⟨W,hW,hqW,hWc,hWtail,hsecond⟩ :=
    actualMaximalOrdinaryTail_full_source_timeD S hS circle0 side anchor q hqtail
  let U := V ∩ W
  have hU : IsOpen U := hV.inter hW
  have hUc : U ⊆ chartDomain AdjointModel (V := Fiber S.bundle) q := fun _ hz => hVc hz.1
  have hUtail : ∀ z ∈ U, (extChartAt (𝓡 4) q).symm z ∈ actualPhysicalTailSet S side :=
    fun z hz => hVtail z hz.1
  refine ⟨U,hU,⟨hqV,hqW⟩,hUc,hUtail,?_⟩
  intro u₂ w₂ psi psiTime hpsi hpsiTime hcpsi hu₂w₂ hspsi
  dsimp only
  obtain ⟨D,hD,hdata,hsource⟩ := hsecond u₂ w₂ psi psiTime hpsi hpsiTime hcpsi hu₂w₂ hspsi
  let T := actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u₂ psi
  have hdataU : actualOrdinaryOneWeakGreenData S q U T D := by
    refine ⟨?_,?_,?_⟩
    · intro b out P hP hPU
      exact hdata.1 b out P hP (fun z hz => (hPU hz).2)
    · intro a b out P hP hPU
      exact hdata.2.1 a b out P hP (fun z hz => (hPU hz).2)
    · intro a b out test ht hc hs
      exact hdata.2.2 a b out test ht hc (fun z hz => (hs hz).2)
  refine ⟨D,fun P hP hPU => hD P hP (fun z hz => (hPU hz).2),hdataU,?_,?_,?_⟩
  · filter_upwards [hsource] with z hz hzU
    exact hz hzU.2
  · filter_upwards [hsource] with z hz hzU i
    exact actualSignedOrdinary_transpose_source_at S hS circle0 side anchor q u₂ w₂ psi psiTime
      z (hUc hzU) (hUtail z hzU) (D z) (hz hzU.2).1 (hz hzU.2).2 i
  · intro u₁ w₁ chi chiTime hchi hchiTime hcchi hu₁w₁ hschi
    let A := actualOrdinaryModelTensor S q
      (actualSignedBoundarySuspension S (if side then 1 else -1) circle0 side anchor u₁ chi)
    let G := actualOrdinaryModelTensor S q (actualPhysicalFullSourceEncoding S circle0 side anchor u₁ w₁ chi chiTime)
    have hcside : (if side then (1 : ℝ) else -1)*(if side then 1 else -1)=1 := by
      cases side <;> norm_num
    have hA (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U) : MemLp A 2 (volume.restrict P) :=
      actualSignedBoundarySuspension_ordinary_model_memLp S hS circle0 side anchor q _ hcside u₁ chi
        (continuous_iff_continuousAt.mpr (fun t => (hchi t).continuousAt)) hcchi P hP (hPU.trans hUc)
    have hG (P : Set (Model 4)) (hP : IsCompact P) (hPU : P ⊆ U) : MemLp G 2 (volume.restrict P) :=
      actualPhysicalFullSource_ordinary_model_memLp S hS circle0 side anchor q u₁ w₁ chi chiTime
        hchi hchiTime hcchi P hP (hPU.trans hUc)
    have hcoeff (E : NormalOneTensor) := actualOrdinaryTranspose_coefficients_locallyL2
      S circle0 side anchor q hS U hUc hUtail A G hA hG E
    have hscalar := actualFiniteCovariantSmoothWeak_scalar U (actualOrdinaryLowerTensorOperator S q)
      (actualOrdinaryJetPairingOperator S circle0 side anchor q A)
      (actualOrdinaryValuePairingOperator S circle0 side anchor q G)
      (fun E => (hcoeff E).1) (fun E => (hcoeff E).2.1) (fun E => (hcoeff E).2.2)
      (fun R hR hcR hsR => (hmax R hR hcR (fun z hz => (hsR hz).1)
        u₁ w₁ chi chiTime hchi hchiTime hcchi hu₁w₁ hschi).2.2)
    intro eta heta hceta hseta
    exact actualOrdinaryTranspose_prescribed_tensor_test S hS circle0 side anchor q U hU hUc hUtail
      A G hA hG hscalar T D hdataU eta heta hceta hseta

#print axioms actualFiniteCovariantSmoothWeak_scalar
#print axioms actualSignedOrdinary_transpose_source_at
#print axioms exists_actualOrdinaryTwoMaximal_h1
end KnotHolonomy.ContractRevision20261030.ActualOrdinaryMaximalTranspose
end
