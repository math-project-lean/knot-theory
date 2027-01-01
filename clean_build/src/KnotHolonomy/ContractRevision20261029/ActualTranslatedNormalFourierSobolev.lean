import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalWeakPartials
import KnotHolonomy.ContractRevision20261029.ActualWeakCurvatureFirstJet

/-!
The SAME actual translated normal tensor of the original completion has
all remaining local Fourier orders. The original fixed B/LC weak partial
identity includes axis-crossing tests. The actual weak and regular
curvature H2 callers use their already proved original realization.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalFourierSobolev
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeCovariantCalculus NativeFourierRegularity NativeModelScalarCoordinates
open NativeCoverCoefficientCurvature NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.ActualSolutionCurvature
open KnotHolonomy.ContractRevision20261021.ActualContinuousCurvature
open ActualTranslatedNormalTensorJet ActualTranslatedNormalWeakJets
open ActualTranslatedNormalWeakPartials ActualWeakCurvatureFirstJet

/-- Local Fourier regularity transfers under the SAME full-compact AE
identification; no replacement norm or regularity premise is introduced. -/
private theorem localFourierSobolev_congr_compact
    (U : Set (Model 4)) (f g : Model 4 → ℝ) (r : ℝ)
    (hf : nativeLocalFourierSobolev U f r)
    (heq : ∀ Q : Set (Model 4), IsCompact Q → Q ⊆ U → f =ᵐ[volume.restrict Q] g) :
    nativeLocalFourierSobolev U g r := by
  refine ⟨fun Q hQ hQU => (memLp_congr_ae (heq Q hQ hQU)).mp (hf.1 Q hQ hQU),?_⟩
  intro psi hpsi hcompact hsub hLp
  have hLf := nativeLocalFourierSobolev_cutoff_memLp hf psi hpsi hcompact hsub
  have hfg : (fun z => psi z*f z) =ᵐ[volume] fun z => psi z*g z := by
    have hq := (ae_restrict_iff' hcompact.measurableSet).mp (heq _ hcompact hsub)
    filter_upwards [hq] with z hz
    by_cases hzs : z ∈ tsupport psi
    · rw [hz hzs]
    · rw [image_eq_zero_of_notMem_tsupport hzs,zero_mul,zero_mul]
  rw [← nativeRealL2Distribution_ae_congr _ _ hLf hLp hfg]
  exact hf.2 psi hpsi hcompact hsub hLf

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (U : Set (Model 4)) (hU : IsOpen U)
  (hsub : U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ U → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ U → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)

include hS hU hsub hend ht in
/-- The SAME original canonical family has all remaining local Fourier
orders after the actual translation, including the full normal axis. -/
theorem actualTranslatedScalarJet_localFourierSobolev
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (ell : ℕ) :
    ∀ (j : Fin (k+1)), j.val+ell ≤ k →
      ∀ (index : Fin (tensorRank p j.val) → Fin 4) (out : Fin coefficientDimension),
        nativeLocalFourierSobolev U
          (actualTranslatedScalarJet S hS side anchor c hc q₀ s p k v j index out) (ell : ℝ) := by
  have hB := (referenceCoverCoefficients_condition S hS s).1.mono hsub
  induction ell with
  | zero =>
      intro j hj index out
      simpa only [Nat.cast_zero] using nativeLocalFourierSobolev_order_zero _ _
        (actualTranslatedScalarJet_locallyL2 S hS
          side anchor q₀ s U hsub hend ht c hc p k v j index out)
  | succ ell ih =>
      intro j hj
      let i : Fin k := ⟨j.val,by omega⟩
      have ha := ih i.castSucc (by dsimp [i]; omega)
      have hda := ih i.succ (by dsimp [i]; omega)
      have hgain := nativeModelWeakTensor_localFourier_gain coefficientBasis
        (actualAtlasCoverSmoothMetric S hS s) (referenceCoverCoefficients S hS s) U hU hB
        (actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v i.castSucc)
        (actualTranslatedCanonicalWeakJet S hS side anchor c hc q₀ s p k v i.succ)
        (ell : ℝ) ha hda
        (fun direction index out test htest hcompact hsub =>
          actualTranslatedScalarJet_test_identity S hS side anchor q₀ s U hU
            ‹U ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart›
            hend ht c hc p k v i direction index out test htest hcompact hsub)
      have hell : ((ell+1 : ℕ) : ℝ) = (ell : ℝ)+1 := by simp
      rw [hell]
      convert hgain using 1 <;> rfl

include hS hU hsub hend ht in
/-- Every given original phi=1 physical representative itself has the
translated full normal regularity, via its SAME original zero jet. -/
theorem originalPhysical_translatedScalar_localFourierSobolev
    (c : ℝ) (hc : 0 ≤ c) (p k : ℕ)
    (v : Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k) (T : CovariantTensor S.bundle p)
    (hT : PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint p k (fun _ => 1) v T)
    (index : Fin p → Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev U (nativeModelScalarTensorCoefficient coefficientBasis
      (actualTranslatedNormalTensor S side anchor c hc q₀ s T) index out) (k : ℝ) := by
  apply localFourierSobolev_congr_compact U
    (actualTranslatedScalarJet S hS side anchor c hc q₀ s p k v 0 index out) _ _
    (actualTranslatedScalarJet_localFourierSobolev S hS
      side anchor q₀ s U hU hsub hend ht c hc p k v k 0 (by simp) index out)
  intro Q hQ hQU
  filter_upwards [actualTranslatedCanonicalWeakJet_zero_ae S hS
    side anchor q₀ s Q hQ (hQU.trans hsub)
    (fun z hz => hend z (hQU hz)) (fun z hz => ht z (hQU hz)) c hc p k v T hT] with z hz
  exact congrArg (nativeModelScalarTensorProjection coefficientBasis index out) hz

include hS hU hsub hend ht in
/-- The SAME actual weak curvature supplies translated local H2. Its
original H2 realization is already proved and is not a new input. -/
theorem actualWeakCurvature_translatedScalar_localFourier_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (c : ℝ) (hc : 0 ≤ c) (index : Fin 2 → Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev U (nativeModelScalarTensorCoefficient coefficientBasis
      (actualTranslatedNormalTensor S side anchor c hc q₀ s
        (fun q => (actualCurvature S hS u q).toContinuousMultilinearMap)) index out) 2 := by
  exact originalPhysical_translatedScalar_localFourierSobolev S hS
    side anchor q₀ s U hU hsub hend ht c hc 2 2 (actualCurvatureSobolevTwo S hS hAbelian u) _
    (actualCurvatureSobolevTwo_realizes S hS hAbelian u) index out

include hS hU hsub hend ht in
/-- The already fixed regular representative has the SAME conclusion,
using the SAME original H2 completion element and actual translation. -/
theorem actualRegularCurvature_translatedScalar_localFourier_two
    (hAbelian : EndpointIndexContracts.AbelianBoundary S)
    (u : KnotHolonomy.ContractRevision20261021.ASDSetup.Raw.Solution S)
    (c : ℝ) (hc : 0 ≤ c) (index : Fin 2 → Fin 4) (out : Fin coefficientDimension) :
    nativeLocalFourierSobolev U (nativeModelScalarTensorCoefficient coefficientBasis
      (actualTranslatedNormalTensor S side anchor c hc q₀ s
        (fun q => (actualRegularCurvature S hS u q).toContinuousMultilinearMap)) index out) 2 := by
  exact originalPhysical_translatedScalar_localFourierSobolev S hS
    side anchor q₀ s U hU hsub hend ht c hc 2 2 (actualCurvatureSobolevTwo S hS hAbelian u) _
    (actualCurvatureSobolevTwo_realizes_regular S hS hAbelian u) index out

#print axioms actualTranslatedScalarJet_localFourierSobolev
#print axioms originalPhysical_translatedScalar_localFourierSobolev
#print axioms actualWeakCurvature_translatedScalar_localFourier_two
#print axioms actualRegularCurvature_translatedScalar_localFourier_two
end KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalFourierSobolev
end
