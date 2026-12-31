import KnotHolonomy.ProofContracts20261013.ClassicalPairing
import KnotHolonomy.ProofContracts20261013.ClassicalSpectral
import KnotHolonomy.ContractRevision20261024.SourceOrientation
import KnotHolonomy.ContractRevision20261024.SeifertMatrixAlgebra

/-!
SOURCE pairing specification for the new epoch.

The positive Gauss map below is pinned to actual positive raw normal time on
the existing carrier. Its realization by the transposed raw bilinear matrix
is an OUTPUT, not an assumption silently added to the old task input and not
a definition of physical linking. Full real LT and rational 4D scopes remain
distinct. The actual all-loop Gauss maps are constructed from the proved
two-sided whole-carrier separation. Their degree/pairing identification remains
an output. The all-real numeric SOURCE claim is transported from exactly the
original raw all-real claim; this does not establish physical linking.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Set
open scoped Manifold ContDiff

run_cmd Lean.logInfo "SOURCE_PAIRING_CONTRACT_MODULE_START"

namespace KnotHolonomy.ContractRevision20261024.SourcePairingContract
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open IntegralSingularLoopClass IntegralHurewiczPhysicalBasis
open IntegralHurewiczSphereEquator IntegralTorusGaussCycle
open TargetLinkingGaussMap
open KnotHolonomy.ProofContracts20261013.Classical
open KnotHolonomy.Dots.Interface
open KnotHolonomy.Geometry KnotHolonomy.Family

local instance (m : ℕ) (hm : 0 < m) :
    ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
local instance (m : ℕ) (hm : 0 < m) :
    IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm

/-- Concrete transpose of the existing raw degree matrix on the SAME integral basis. -/
def sourceCandidatePairing (m : ℕ) (hm : 0 < m) :
    TargetSurfaceH1Z m hm →ₗ[ℤ] TargetSurfaceH1Z m hm →ₗ[ℤ] ℤ :=
  Matrix.toBilin (targetCarrierIntegralBasis m hm) (actualGaussMatrixZ m hm).transpose

/-- Same actual loops and clocks; SOURCE has positive raw time, before reflection. -/
def sourceLoopGaussDifference (m : ℕ) (hm : 0 < m)
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ)
    (q : Torus) : TargetLinkingGaussMap.E3 :=
  r3ToE3 ((closedLoopMap β q.2 : PositiveCarrier m hm) : Space) -
    r3ToE3 (TargetSeifertPairing.rawNormalOffset m hm ε (closedLoopMap α q.1))

def IsActualSourcePositiveLoopGaussMap (m : ℕ) (hm : 0 < m)
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b)
    (ε : ℝ) (G : C(Torus, Sphere2)) : Prop :=
  ∀ q : Torus, (G q : TargetLinkingGaussMap.E3) =
    ‖sourceLoopGaussDifference m hm α β ε q‖⁻¹ •
      sourceLoopGaussDifference m hm α β ε q

theorem sourceLoopGaussDifference_continuous (m : ℕ) (hm : 0 < m)
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ) :
    Continuous (sourceLoopGaussDifference m hm α β ε) := by
  apply Continuous.sub
  · exact r3ToE3.continuous.comp
      ((positiveInclusion_contMDiff m hm).continuous.comp
        ((closedLoopMap β).continuous.comp continuous_snd))
  · exact r3ToE3.continuous.comp
      ((TargetSeifertPairing.rawNormalOffset_contMDiff m hm ε).continuous.comp
        ((closedLoopMap α).continuous.comp continuous_fst))

/-- Whole-carrier separation supplies nonvanishing for EVERY actual loop pair. -/
theorem sourceLoopGaussDifference_ne_zero (m : ℕ) (hm : 0 < m)
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (q : Torus) : sourceLoopGaussDifference m hm α β ε q ≠ 0 := by
  intro hzero
  have heq := r3ToE3_injective (sub_eq_zero.mp hzero)
  have hn := TargetPushOffSeparation.rawNormalOffset_small_not_mem m hm ε
    (by simpa only [abs_of_pos hε.1] using hε.2) (ne_of_gt hε.1)
    (closedLoopMap α q.1)
  apply hn
  rw [← heq]
  exact (closedLoopMap β q.2).property

/-- A genuine positive-SOURCE map, with no arbitrary map/degree witness supplied. -/
def actualSourcePositiveLoopGaussMap (m : ℕ) (hm : 0 < m)
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    C(Torus, Sphere2) :=
  normalizeToSphere2 (sourceLoopGaussDifference m hm α β ε)
    (sourceLoopGaussDifference_continuous m hm α β ε)
    (sourceLoopGaussDifference_ne_zero m hm α β ε hε)

theorem actualSourcePositiveLoopGaussMap_spec (m : ℕ) (hm : 0 < m)
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    IsActualSourcePositiveLoopGaussMap m hm α β ε
      (actualSourcePositiveLoopGaussMap m hm α β ε hε) := fun _ => rfl

/-- The map is fixed by its physical normalized vector; its degree cannot be chosen. -/
theorem actualSourcePositiveLoopGaussMap_unique (m : ℕ) (hm : 0 < m)
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (G : C(Torus, Sphere2)) (hG : IsActualSourcePositiveLoopGaussMap m hm α β ε G) :
    G = actualSourcePositiveLoopGaussMap m hm α β ε hε := by
  apply ContinuousMap.ext
  intro q
  apply Subtype.ext
  exact hG q

run_cmd Lean.logInfo "SOURCE_PAIRING_CONTRACT_GAUSS_MAP_DONE"

/-- Every loop and every allowed positive offset; no degree certificate supplied as input. -/
def SourcePairingRealizationGoal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
    ∀ (a b : PositiveCarrier m hm) (α : Path a a) (β : Path b b)
      (ε : ℝ), ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) →
      ∃ G : C(Torus, Sphere2), IsActualSourcePositiveLoopGaussMap m hm α β ε G ∧
        sourceCandidatePairing m hm (loopClassZ α) (loopClassZ β) = gaussCoordinate G

/-- Exact parameter relation only; the legacy realization theorem covers positive epsilon,
so this identity alone does NOT supply SOURCE positive-map realization. -/
theorem sourceLoopGaussDifference_eq_legacy_negativeTime (m : ℕ) (hm : 0 < m)
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ) :
    sourceLoopGaussDifference m hm α β ε = loopGaussDifference m hm α β (-ε) := by
  funext q
  simp only [sourceLoopGaussDifference, loopGaussDifference, neg_neg]

/-- Hermitian matrix computed from the transposed raw entries, at the SAME z. -/
def sourceCandidateLTMatrix (m : ℕ) (hm : 0 < m) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => (1 - z) * (actualGaussMatrixZ m hm j i : ℂ) +
    (1 - star z) * (actualGaussMatrixZ m hm i j : ℂ)

theorem sourceCandidateLTMatrix_eq_transpose (m : ℕ) (hm : 0 < m) (z : ℂ) :
    sourceCandidateLTMatrix m hm z = (actualSurfaceLTMatrix m hm z).transpose := by
  ext i j
  rfl

theorem sourceCandidateLTMatrix_eq_conj (m : ℕ) (hm : 0 < m) (z : ℂ) :
    sourceCandidateLTMatrix m hm z = (actualSurfaceLTMatrix m hm z).map star := by
  ext i j
  simp [sourceCandidateLTMatrix, actualSurfaceLTMatrix, Matrix.map_apply, add_comm]

theorem sourceCandidateLTMatrix_isHermitian (m : ℕ) (hm : 0 < m) (z : ℂ) :
    (sourceCandidateLTMatrix m hm z).IsHermitian := by
  change (sourceCandidateLTMatrix m hm z).conjTranspose = sourceCandidateLTMatrix m hm z
  ext i j
  simp [Matrix.conjTranspose_apply, sourceCandidateLTMatrix, add_comm]

def sourceCandidateLTSignature (m : ℕ) (hm : 0 < m) (z : ℂ) : ℤ :=
  let ev := (sourceCandidateLTMatrix_isHermitian m hm z).eigenvalues
  ((Finset.univ.filter (fun i => 0 < ev i)).card : ℤ) -
    ((Finset.univ.filter (fun i => ev i < 0)).card : ℤ)

/-- All real frequencies strictly above birth through the INCLUDED upper endpoint. -/
def SourceFullRealLTGoal : Prop :=
  ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
    ∀ x : ParameterInterval m, birthFrequency (m : ℝ) < (x : ℝ) →
      sourceCandidateLTSignature m hm (spectralUnit (x : ℝ)) = -2

/-- Numeric inertia transport at the SAME frequency and for the SAME actual raw entries.
The physical SOURCE linking identification is not asserted by this theorem. -/
theorem sourceCandidateLTSignature_eq_neg_two_of_raw (m : ℕ) (hm : 0 < m) (z : ℂ)
    (hraw : actualSurfaceLTSignature m hm z = -2) :
    sourceCandidateLTSignature m hm z = -2 := by
  have h := SeifertMatrixAlgebra.negative_signature_transpose
    (actualSurfaceLTMatrix_isHermitian m hm z)
    (by simpa [SeifertMatrixAlgebra.signature, actualSurfaceLTSignature] using hraw)
  unfold sourceCandidateLTSignature
  have heq := sourceCandidateLTMatrix_eq_transpose m hm z
  cases heq
  simpa [SeifertMatrixAlgebra.signature] using h

/-- Entire original real interval retained, including the upper endpoint. -/
theorem sourceFullRealLT_of_raw
    (hraw : ∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
      ∀ x : ParameterInterval m, birthFrequency (m : ℝ) < (x : ℝ) →
        actualSurfaceLTSignature m hm (spectralUnit (x : ℝ)) = -2) :
    SourceFullRealLTGoal := by
  intro m hm hm2 x hx
  exact sourceCandidateLTSignature_eq_neg_two_of_raw m hm (spectralUnit (x : ℝ))
    (hraw m hm hm2 x hx)

/-- The actual geometric realization remains in the output next to the inertia computation. -/
def SourceClassicalOutput : Prop := SourcePairingRealizationGoal ∧ SourceFullRealLTGoal


run_cmd Lean.logInfo "SOURCE_PAIRING_CONTRACT_PUBLIC_DONE"

private def data_sourceCandidatePairing_type :
    ∀ (m : ℕ) (hm : 0 < m),
    TargetSurfaceH1Z m hm →ₗ[ℤ] TargetSurfaceH1Z m hm →ₗ[ℤ] ℤ :=
  @sourceCandidatePairing

private theorem data_sourceCandidatePairing_value :
    @sourceCandidatePairing =
      (fun (m : ℕ) (hm : 0 < m) =>
       Matrix.toBilin (targetCarrierIntegralBasis m hm) (actualGaussMatrixZ m hm).transpose) := rfl

private def data_sourceLoopGaussDifference_type :
    ∀ (m : ℕ) (hm : 0 < m)
        {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ)
        (q : Torus),
    TargetLinkingGaussMap.E3 :=
  @sourceLoopGaussDifference

private theorem data_sourceLoopGaussDifference_value :
    @sourceLoopGaussDifference =
      (fun (m : ℕ) (hm : 0 < m) {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ) (q : Torus) =>
       r3ToE3 ((closedLoopMap β q.2 : PositiveCarrier m hm) : Space) -
           r3ToE3 (TargetSeifertPairing.rawNormalOffset m hm ε (closedLoopMap α q.1))) := rfl

private def data_IsActualSourcePositiveLoopGaussMap_type :
    ∀ (m : ℕ) (hm : 0 < m)
        {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b)
        (ε : ℝ) (G : C(Torus, Sphere2)),
    Prop :=
  @IsActualSourcePositiveLoopGaussMap

private theorem data_IsActualSourcePositiveLoopGaussMap_value :
    @IsActualSourcePositiveLoopGaussMap =
      (fun (m : ℕ) (hm : 0 < m) {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ) (G : C(Torus, Sphere2)) =>
       ∀ q : Torus, (G q : TargetLinkingGaussMap.E3) =
           ‖sourceLoopGaussDifference m hm α β ε q‖⁻¹ •
             sourceLoopGaussDifference m hm α β ε q) := rfl

private def data_actualSourcePositiveLoopGaussMap_type :
    ∀ (m : ℕ) (hm : 0 < m)
        {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ)
        (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)),
    C(Torus, Sphere2) :=
  @actualSourcePositiveLoopGaussMap

private theorem data_actualSourcePositiveLoopGaussMap_value :
    @actualSourcePositiveLoopGaussMap =
      (fun (m : ℕ) (hm : 0 < m) {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) =>
       normalizeToSphere2 (sourceLoopGaussDifference m hm α β ε)
           (sourceLoopGaussDifference_continuous m hm α β ε)
           (sourceLoopGaussDifference_ne_zero m hm α β ε hε)) := rfl

private def data_SourcePairingRealizationGoal_type :
    Prop :=
  @SourcePairingRealizationGoal

private theorem data_SourcePairingRealizationGoal_value :
    @SourcePairingRealizationGoal =
      (∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
           ∀ (a b : PositiveCarrier m hm) (α : Path a a) (β : Path b b)
             (ε : ℝ), ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) →
             ∃ G : C(Torus, Sphere2), IsActualSourcePositiveLoopGaussMap m hm α β ε G ∧
               sourceCandidatePairing m hm (loopClassZ α) (loopClassZ β) = gaussCoordinate G) := rfl

private def data_sourceCandidateLTMatrix_type :
    ∀ (m : ℕ) (hm : 0 < m) (z : ℂ),
    Matrix (Fin 2) (Fin 2) ℂ :=
  @sourceCandidateLTMatrix

private theorem data_sourceCandidateLTMatrix_value :
    @sourceCandidateLTMatrix =
      (fun (m : ℕ) (hm : 0 < m) (z : ℂ) =>
       fun i j => (1 - z) * (actualGaussMatrixZ m hm j i : ℂ) +
           (1 - star z) * (actualGaussMatrixZ m hm i j : ℂ)) := rfl

private def data_sourceCandidateLTSignature_type :
    ∀ (m : ℕ) (hm : 0 < m) (z : ℂ),
    ℤ :=
  @sourceCandidateLTSignature

private theorem data_sourceCandidateLTSignature_value :
    @sourceCandidateLTSignature =
      (fun (m : ℕ) (hm : 0 < m) (z : ℂ) =>
       let ev := (sourceCandidateLTMatrix_isHermitian m hm z).eigenvalues
       ((Finset.univ.filter (fun i => 0 < ev i)).card : ℤ) -
         ((Finset.univ.filter (fun i => ev i < 0)).card : ℤ)) := rfl

private def data_SourceFullRealLTGoal_type :
    Prop :=
  @SourceFullRealLTGoal

private theorem data_SourceFullRealLTGoal_value :
    @SourceFullRealLTGoal =
      (∀ (m : ℕ) (hm : 0 < m), 2 ≤ m →
           ∀ x : ParameterInterval m, birthFrequency (m : ℝ) < (x : ℝ) →
             sourceCandidateLTSignature m hm (spectralUnit (x : ℝ)) = -2) := rfl

private def data_SourceClassicalOutput_type :
    Prop :=
  @SourceClassicalOutput

private theorem data_SourceClassicalOutput_value :
    @SourceClassicalOutput =
      (SourcePairingRealizationGoal ∧ SourceFullRealLTGoal) := rfl

run_cmd Lean.logInfo "SOURCE_PAIRING_CONTRACT_DATA_DONE"

end KnotHolonomy.ContractRevision20261024.SourcePairingContract

run_cmd Lean.logInfo "SOURCE_EOF"
