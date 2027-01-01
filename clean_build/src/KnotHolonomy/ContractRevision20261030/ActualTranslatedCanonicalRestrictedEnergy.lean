import KnotHolonomy.ContractRevision20261029.ActualTranslatedNormalWeakJets
import KnotHolonomy.ContractRevision20261030.ActualReferencePairClosure
import KnotHolonomy.ContractRevision20261030.ActualCanonicalH0PhysicalReadout
import KnotHolonomy.ContractRevision20261029.ActualNormalCoulombValueL2

set_option maxHeartbeats 8000000

/-!
SOURCE_ONLY: no elaboration, native execution or axiom inspection.

The old translated weak-jet L2 theorem coarsens its right-hand side to
the global Sobolev norm. Here the original measurable translated-patch
estimate is retained before that coarsening. The original canonical
Lp coefficient is strongly measurable, so no new physical measurable
representative or source regularity premise is needed.

Every right-hand side below is restricted to the exact translated image
of one fixed full normal-cover patch. Constants precede c and all pair
values. The low-pair wrapper uses only p=1, k=0, j=0. Its chosen physical
canonical tensor is connected to the existing translated weak family
AE on the compact set, rather than declared equal pointwise.

For genuine high forcing the all-rank theorem may be used with its
already admitted original order m-1 jets. It must not be instantiated
with unknown higher jets of the low pair. This file supplies no PDE
admission, translated Hodge identity, overlap sum or global high lift.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold BigOperators ENNReal

namespace KnotHolonomy.ContractRevision20261030.ActualTranslatedCanonicalRestrictedEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint CovariantSobolev
open KnotHolonomy.ContractRevision20261020
open PositiveWeightSupply NativeEndReferenceCalculus NativeEndPhysicalInverse
open NativeTranslatedCoverGradient NativeTranslatedCoverPatch NativeTranslatedNormalMeasure
open NativeNormalCoverAlmostEverywhere NativeCovariantCalculus
open KnotHolonomy.ContractRevision20261021.ASDDomains
open KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev
open KnotHolonomy.ContractRevision20261021.FaithfulCompletion
open KnotHolonomy.ContractRevision20261029
open ActualTranslatedNormalTensorJet ActualTranslatedNormalCoreLimit ActualTranslatedNormalWeakJets
open ActualCanonicalCoverLinear ActualCanonicalChartLinear ActualNormalCoulombValueL2
open ActualNormalOneFormJetExpansion
open KnotHolonomy.ContractRevision20261030
open ActualRegularBackgroundDifference ActualOriginalLowerClosure ActualReferencePairClosure
open ActualCanonicalH0PhysicalReadout

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
local instance : MeasurableSpace (ASDGeometry.Complement S.completion) :=
  borel (ASDGeometry.Complement S.completion)
local instance : BorelSpace (ASDGeometry.Complement S.completion) := ⟨rfl⟩
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace

variable (side : Bool) (anchor : endSource (G := S.completion) side)
  (q0 : ASDGeometry.Complement S.completion) (s : Completion.Surface d)
  (Q : Set (Model 4)) (hQ : IsCompact Q)
  (hsub : Q ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart)
  (hend : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → (coverPoint nu (S.atlas.charts s).chart z).val ∈ actualEndOpen S.completion side)
  (ht : ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
    z.val ∈ Q → 1 < actualAttachedTime d (coverPoint nu (S.atlas.charts s).chart z).val)

include hS hQ hsub hend ht in
/-- One baseline tensor/volume constant works for every existing
canonical jet, rank and outward shift. No global energy is repeated. -/
theorem actualTranslatedCanonicalWeakJet_restricted_energy_uniform :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
    ∃ B : ℝ, 0 < B ∧ ∃ L : ℝ≥0∞, L < ⊤ ∧
      ∀ (p k : ℕ) (c : ℝ) (hc : 0 ≤ c)
        (v : OriginalTensorSobolevModule S p k) (j : Fin (k+1)),
      (∫⁻ z in Q, ‖actualTranslatedCanonicalWeakJet S hS side anchor c hc q0 s p k v j z‖ₑ ^ (2 : ℕ)) ≤
        (ENNReal.ofReal (B ^ tensorRank p j.val)) ^ (2 : ℕ) * L *
        ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
          nativeTranslatedCoverPatchSource S q0 s Q, ‖v.val j q‖ₑ ^ (2 : ℕ) ∂S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,hpoint⟩ := actualTranslatedNormalTensor_new_coefficient_norm_bound S hS s Q hQ
  obtain ⟨L,hL,hmeasure⟩ := nativeTranslatedCoverPatch_lintegral_le S hS S.measure hS.volume
    side anchor q0 s Q hQ hsub hend ht
  refine ⟨B,hB,L,hL,?_⟩
  intro p k c hc v j
  let C : ℝ≥0∞ := (ENNReal.ofReal (B ^ tensorRank p j.val)) ^ (2 : ℕ)
  let H : ASDGeometry.Complement S.completion → ℝ≥0∞ := fun q => ‖v.val j q‖ₑ ^ (2 : ℕ)
  have hC : C ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hH : Measurable H := by
    simpa only [H,Function.comp_apply,ofReal_norm] using
      (ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable (v.val j)).norm.measurable)).pow_const
        (2 : ℕ)
  have hp : ∀ᵐ z ∂volume.restrict Q,
      ‖actualTranslatedCanonicalWeakJet S hS side anchor c hc q0 s p k v j z‖ₑ ^ (2 : ℕ) ≤
        C * H (nativeTranslatedCoverBase S side anchor c hc q0 s z) := by
    filter_upwards [ae_restrict_mem hQ.measurableSet,
      ae_restrict_of_ae actualNormalProjection_ne_zero_ae] with z hz hn
    let zz : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
      ⟨z,actualOffAxisSource_mem_of_normalProjection_ne_zero S.completion nu
        (S.atlas.charts s).chart z (hsub hz) hn⟩
    have hb := hpoint (tensorRank p j.val) side anchor c hc q0
      (actualCanonicalWeakTensorJet S hS p k v j) zz hz (hend zz hz) (ht zz hz)
    rw [actualCanonicalWeakTensorJet_coefficient] at hb
    have he : ‖actualTranslatedCanonicalWeakJet S hS side anchor c hc q0 s p k v j z‖ₑ ≤
        ENNReal.ofReal (B ^ tensorRank p j.val) *
          ‖v.val j (nativeTranslatedCoverBase S side anchor c hc q0 s z)‖ₑ := by
      simpa only [actualTranslatedCanonicalWeakJet,zz,
        ENNReal.ofReal_mul (pow_nonneg hB.le _),ofReal_norm] using ENNReal.ofReal_le_ofReal hb
    exact (pow_le_pow_left₀ (by positivity) he 2).trans_eq (mul_pow _ _ _)
  calc
    _ ≤ ∫⁻ z in Q, C * H (nativeTranslatedCoverBase S side anchor c hc q0 s z) :=
      lintegral_mono_ae hp
    _ = C * ∫⁻ z in Q, H (nativeTranslatedCoverBase S side anchor c hc q0 s z) :=
      lintegral_const_mul' _ _ hC
    _ ≤ C * (L * ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
        nativeTranslatedCoverPatchSource S q0 s Q, H q ∂S.measure) :=
      mul_le_mul le_rfl (hmeasure c hc H hH) bot_le bot_le
    _ = _ := by rw [mul_assoc]

include hS hQ hsub hend ht in
/-- The original H0 canonical physical tensor is the SAME tensor AE
after actual translation. Only k=0 is used in this quantitative caller. -/
theorem actualTranslatedCanonicalH0_restricted_energy_uniform (p : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (v : OriginalTensorSobolevModule S p 0),
      MemLp (actualTranslatedNormalTensor S side anchor c hc q0 s
        (actualCanonicalTensor S hS p 0 0 v)) 2 (volume.restrict Q) ∧
      (∫⁻ z in Q, ‖actualTranslatedNormalTensor S side anchor c hc q0 s
        (actualCanonicalTensor S hS p 0 0 v) z‖ₑ ^ (2 : ℕ)) ≤
        C * ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
          nativeTranslatedCoverPatchSource S q0 s Q, ‖v.val 0 q‖ₑ ^ (2 : ℕ) ∂S.measure := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle; letI := S.adjoint.vectorBundle; letI := S.adjoint.smoothBundle
  obtain ⟨B,hB,L,hL,hbound⟩ := actualTranslatedCanonicalWeakJet_restricted_energy_uniform
    S hS side anchor q0 s Q hQ hsub hend ht
  obtain ⟨C0,hC0,hL2⟩ := actualTranslatedCanonicalWeakJet_L2_uniform
    S hS side anchor q0 s Q hQ hsub hend ht p 0
  refine ⟨(ENNReal.ofReal (B ^ p)) ^ (2 : ℕ) * L,
    ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hL,?_⟩
  intro c hc v
  have he := actualTranslatedCanonicalWeakJet_zero_ae S hS side anchor q0 s Q hQ hsub hend ht
    c hc p 0 v (actualCanonicalTensor S hS p 0 0 v) (actualCanonicalH0_physical S hS p v)
  refine ⟨(memLp_congr_ae he).mp (hL2 c hc v 0).1,?_⟩
  calc
    _ = ∫⁻ z in Q, ‖actualTranslatedCanonicalWeakJet S hS side anchor c hc q0 s p 0 v 0 z‖ₑ ^ (2 : ℕ) :=
      lintegral_congr_ae (he.symm.mono (fun z hz => by rw [hz]))
    _ ≤ _ := by simpa only [tensorRank,Fin.val_zero,Nat.add_zero] using hbound p 0 c hc v 0

/-- The literal frozen finite real row is a fixed continuous linear
readout of the tensor. It contains no time-shift parameter. -/
def actualNormalFrozenScalarValueMap (z0 : Model 4) (j : Fin 4)
    (out : Fin coefficientDimension) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel) →L[ℝ] ℝ :=
  (coefficientBasis.coord out).toContinuousLinearMap.comp
    (∑ l : Fin 4, nativeNormalFrozenFrameMatrix S s z0 l j •
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Model 4) AdjointModel
        (fun _ => EuclideanSpace.basisFun (Fin 4) ℝ l))

theorem actualNormalFrozenScalarValueMap_apply (z0 : Model 4) (j : Fin 4)
    (out : Fin coefficientDimension)
    (T : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Model 4) AdjointModel)
    (z : Model 4) :
    actualNormalFrozenScalarValueMap S s z0 j out (T z) =
      actualNormalFrozenScalarCoefficient S s z0 j out T z := by
  simp only [actualNormalFrozenScalarValueMap,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousMultilinearMap.apply_apply,actualNormalFrozenScalarCoefficient,
    actualNormalOneFormFrozenComponent]
  rfl

/-- This is the literal canonical physical low-pair value followed by
the already fixed actual tensor transport and frozen real row readout. -/
def actualTranslatedReferencePairNormalValue (z0 : Model 4)
    (c : ℝ) (hc : 0 ≤ c)
    (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
    (x : actualReferencePairSpace S D0) (j : Fin 4) (out : Fin coefficientDimension) :
    Model 4 → ℝ :=
  actualNormalFrozenScalarCoefficient S s z0 j out
    (actualTranslatedNormalTensor S side anchor c hc q0 s
      (actualCanonicalTensor S hS 1 0 0 (actualReferencePairValue S D0 x)))

private theorem ennreal_finite_sum_term_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ≥0∞) (i : ι) : w i ≤ ∑ a, w a := by
  exact Finset.single_le_sum (f := w) (fun _ _ => bot_le) (Finset.mem_univ i)

include hS hQ hsub hend ht in
/-- A single fixed constant precedes c, D0 and the pair, and controls
every real row's actual squared local L2 norm by the SAME restricted
original zero-jet energy. There is no high jet of x in the statement. -/
theorem actualTranslatedReferencePairNormalValue_restricted_norm_uniform (z0 : Model 4) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (c : ℝ) (hc : 0 ≤ c)
      (D0 : actualGraphSource S →L[ℝ] actualGraphTarget S)
      (x : actualReferencePairSpace S D0) (j : Fin 4) (out : Fin coefficientDimension),
      MemLp (actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x j out)
        2 (volume.restrict Q) ∧
      (eLpNorm (actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x j out)
        2 (volume.restrict Q)) ^ (2 : ℕ) ≤
        C * ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
          nativeTranslatedCoverPatchSource S q0 s Q,
          ‖(actualReferencePairValue S D0 x).val 0 q‖ₑ ^ (2 : ℕ) ∂S.measure := by
  obtain ⟨C0,hC0,hbound⟩ := actualTranslatedCanonicalH0_restricted_energy_uniform
    S hS side anchor q0 s Q hQ hsub hend ht 1
  let A : ℝ≥0∞ := ∑ i : Fin 4 × Fin coefficientDimension,
    ‖actualNormalFrozenScalarValueMap S s z0 i.1 i.2‖ₑ ^ (2 : ℕ)
  have hA : A < ⊤ := ENNReal.sum_lt_top.mpr (fun i _ => ENNReal.pow_lt_top (by simp))
  refine ⟨A*C0,ENNReal.mul_lt_top hA hC0,?_⟩
  intro c hc D0 x j out
  let v := actualReferencePairValue S D0 x
  let T := actualTranslatedNormalTensor S side anchor c hc q0 s (actualCanonicalTensor S hS 1 0 0 v)
  let f := actualTranslatedReferencePairNormalValue S hS side anchor q0 s z0 c hc D0 x j out
  let L := actualNormalFrozenScalarValueMap S s z0 j out
  have hmT : MemLp T 2 (volume.restrict Q) := (hbound c hc v).1
  have hmf : MemLp f 2 (volume.restrict Q) :=
    actualNormalFrozenScalarCoefficient_memLp S s z0 j out T _ hmT
  have hsingle : ‖L‖ₑ ^ (2 : ℕ) ≤ A :=
    ennreal_finite_sum_term_le
      (fun i : Fin 4 × Fin coefficientDimension =>
        ‖actualNormalFrozenScalarValueMap S s z0 i.1 i.2‖ₑ ^ (2 : ℕ)) (j,out)
  have hp (z : Model 4) : ‖f z‖ₑ ^ (2 : ℕ) ≤ A * ‖T z‖ₑ ^ (2 : ℕ) := by
    have he : f z = L (T z) := (actualNormalFrozenScalarValueMap_apply S s z0 j out T z).symm
    rw [he]
    exact ((pow_le_pow_left₀ (by positivity) (L.le_opENorm (T z)) 2).trans_eq
      (mul_pow _ _ _)).trans (mul_le_mul hsingle le_rfl bot_le bot_le)
  have hnorm : eLpNorm f 2 (volume.restrict Q) ^ (2 : ℕ) =
      ∫⁻ z in Q, ‖f z‖ₑ ^ (2 : ℕ) := by
    simpa only [ENNReal.coe_ofNat,NNReal.coe_ofNat,ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hmf.aestronglyMeasurable)
  refine ⟨hmf,?_⟩
  change eLpNorm f 2 (volume.restrict Q) ^ (2 : ℕ) ≤ _
  rw [hnorm]
  calc
    _ ≤ ∫⁻ z in Q, A * ‖T z‖ₑ ^ (2 : ℕ) := lintegral_mono hp
    _ = A * ∫⁻ z in Q, ‖T z‖ₑ ^ (2 : ℕ) := lintegral_const_mul' _ _ hA.ne
    _ ≤ A * (C0 * ∫⁻ q in nativeTranslatedNormalChart S.completion S.metricData side anchor c hc q0 s ''
        nativeTranslatedCoverPatchSource S q0 s Q, ‖v.val 0 q‖ₑ ^ (2 : ℕ) ∂S.measure) :=
      mul_le_mul le_rfl (hbound c hc v).2 bot_le bot_le
    _ = _ := by rw [mul_assoc]

#print axioms actualTranslatedCanonicalWeakJet_restricted_energy_uniform
#print axioms actualTranslatedCanonicalH0_restricted_energy_uniform
#print axioms actualNormalFrozenScalarValueMap_apply
#print axioms actualTranslatedReferencePairNormalValue_restricted_norm_uniform

end KnotHolonomy.ContractRevision20261030.ActualTranslatedCanonicalRestrictedEnergy
end
