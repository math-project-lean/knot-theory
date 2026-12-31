import KnotHolonomy.ContractRevision20261024.SourceGaussHomotopy

/-!
Actual two-sided normal slide on every loop pair. The only geometric supplier
used here is the explicitly stated opposite-side separation of the existing
raw normal offset. It is a lower-level output to be proved from the actual
carrier geometry, not a new field in the task03.06 Input. The following module
constructs the continuous sphere homotopy and proves its integer-degree result.
The final SOURCE pairing theorem must instantiate this supplier by its actual
geometric proof before it is treated as discharged.
-/
noncomputable section
open CategoryTheory ContinuousMap Set
open scoped Topology Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261024.SourcePairingSlide
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open IntegralSingularLoopClass IntegralHurewiczPhysicalBasis
open TargetLinkingGaussMap TargetSeifertPairing IntegralHurewiczSphereSigns
open KnotHolonomy.ProofContracts20261013.Classical
open SourcePairingContract SourceGaussHomotopy

/-- The actual bilinear extension of the transpose reverses the arguments. -/
theorem sourceCandidatePairing_swap (m : ℕ) (hm : 0 < m)
    (x y : TargetSurfaceH1Z m hm) :
    sourceCandidatePairing m hm x y = gaussBilinearForm m hm y x := by
  unfold sourceCandidatePairing gaussBilinearForm
  rw [Matrix.toBilin_apply, Matrix.toBilin_apply, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.transpose_apply]
  ring



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourcePairingSlide.LAST.txt" "SourcePairingSlide_START_NOT_PASS")
  Lean.logInfo "SourcePairingSlide_START_NOT_PASS"

/-- Precisely the geometric assertion needed for the straight normal slide.
Zero on either side is allowed, but equality of the two times is excluded. -/
def OppositeSideSeparationAt (m : ℕ) (hm : 0 < m) (δ : ℝ) : Prop :=
  ∀ (p q : PositiveCarrier m hm) (s t : ℝ),
    |s| < δ → |t| < δ → 0 ≤ s → t ≤ 0 → t < s →
      rawNormalOffset m hm s p ≠ rawNormalOffset m hm t q

variable (m : ℕ) (hm : 0 < m)
local instance : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
local instance : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm

/-- At time zero alpha is positively pushed. At time one beta is negatively
pushed. Both original loops, clocks and the actual generated normal are retained. -/
def slidingDifference
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ) :
    C(unitInterval × Torus, TargetLinkingGaussMap.E3) where
  toFun z :=
    r3ToE3 (rawNormalOffset m hm (-((z.1 : ℝ) * ε)) (closedLoopMap β z.2.2)) -
      r3ToE3 (rawNormalOffset m hm ((1 - (z.1 : ℝ)) * ε) (closedLoopMap α z.2.1))
  continuous_toFun := by
    have htβ : Continuous (fun z : unitInterval × Torus => -((z.1 : ℝ) * ε)) := by
      fun_prop
    have htα : Continuous (fun z : unitInterval × Torus => (1 - (z.1 : ℝ)) * ε) := by
      fun_prop
    have hβ : Continuous (fun z : unitInterval × Torus => closedLoopMap β z.2.2) :=
      (closedLoopMap β).continuous.comp (continuous_snd.comp continuous_snd)
    have hα : Continuous (fun z : unitInterval × Torus => closedLoopMap α z.2.1) :=
      (closedLoopMap α).continuous.comp (continuous_fst.comp continuous_snd)
    exact (r3ToE3.continuous.comp
      ((rawNormalOffset_joint_contMDiff m hm).continuous.comp (htβ.prodMk hβ))).sub
      (r3ToE3.continuous.comp
        ((rawNormalOffset_joint_contMDiff m hm).continuous.comp (htα.prodMk hα)))

theorem slidingDifference_ne_zero
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b)
    (δ ε : ℝ) (hε : 0 < ε) (hεδ : ε < δ)
    (hSep : OppositeSideSeparationAt m hm δ) (z : unitInterval × Torus) :
    slidingDifference m hm α β ε z ≠ 0 := by
  intro hzero
  have heq := r3ToE3_injective (sub_eq_zero.mp hzero)
  have hp : 0 ≤ (z.1 : ℝ) * ε := mul_nonneg z.1.property.1 hε.le
  have hn : 0 ≤ (1 - (z.1 : ℝ)) * ε :=
    mul_nonneg (sub_nonneg.mpr z.1.property.2) hε.le
  apply hSep (closedLoopMap α z.2.1) (closedLoopMap β z.2.2)
    ((1 - (z.1 : ℝ)) * ε) (-((z.1 : ℝ) * ε))
    (by rw [abs_of_nonneg hn]; nlinarith)
    (by rw [abs_neg, abs_of_nonneg hp]; nlinarith)
    hn (neg_nonpos.mpr hp) (by nlinarith)
  exact heq.symm

theorem slidingDifference_zero
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ) (q : Torus) :
    slidingDifference m hm α β ε (0, q) = sourceLoopGaussDifference m hm α β ε q := by
  simp [slidingDifference, sourceLoopGaussDifference]

theorem slidingDifference_one
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ) (q : Torus) :
    slidingDifference m hm α β ε (1, q) = -loopGaussDifference m hm β α ε (torusSwap q) := by
  simp [slidingDifference, loopGaussDifference, torusSwap, neg_sub]



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourcePairingSlide.LAST.txt" "SourcePairingSlide_SLIDING_HOMOTOPY_BEGIN_NOT_PASS")
  Lean.logInfo "SourcePairingSlide_SLIDING_HOMOTOPY_BEGIN_NOT_PASS"

/-- This is a constructed physical normalized-difference homotopy. The old
map is fixed by its complete normalized vector, not by a desired degree. -/
def sourceSlidingHomotopy
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b)
    (δ ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hεδ : ε < δ) (hSep : OppositeSideSeparationAt m hm δ)
    (G : C(Torus, Sphere2)) (hG : IsActualLoopGaussMap m hm β α ε G) :
    (actualSourcePositiveLoopGaussMap m hm α β ε hε).Homotopy
      ((sphereAntipodal (E := TargetLinkingGaussMap.E3)).comp (G.comp torusSwap)) where
  toContinuousMap := normalizeMap (slidingDifference m hm α β ε)
    (slidingDifference_ne_zero m hm α β δ ε hε.1 hεδ hSep)
  map_zero_left q := by
    apply Subtype.ext
    change ‖slidingDifference m hm α β ε (0, q)‖⁻¹ •
        slidingDifference m hm α β ε (0, q) =
      ‖sourceLoopGaussDifference m hm α β ε q‖⁻¹ • sourceLoopGaussDifference m hm α β ε q
    rw [slidingDifference_zero]
  map_one_left q := by
    apply Subtype.ext
    change ‖slidingDifference m hm α β ε (1, q)‖⁻¹ •
        slidingDifference m hm α β ε (1, q) = -(G (torusSwap q) : TargetLinkingGaussMap.E3)
    rw [slidingDifference_one, hG, norm_neg, smul_neg]

/-- Actual SOURCE degree equals the old raw negative-time degree with arguments swapped. -/
theorem sourceGaussCoordinate_eq_raw_swapped
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b)
    (δ ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
    (hεδ : ε < δ) (hSep : OppositeSideSeparationAt m hm δ)
    (G : C(Torus, Sphere2)) (hG : IsActualLoopGaussMap m hm β α ε G) :
    gaussCoordinate (actualSourcePositiveLoopGaussMap m hm α β ε hε) = gaussCoordinate G :=
  (gaussCoordinate_homotopy
    (sourceSlidingHomotopy m hm α β δ ε hε hεδ hSep G hG)).trans
    (gaussCoordinate_antipodal_swap G)



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourcePairingSlide.LAST.txt" "SourcePairingSlide_RAW_PAIRING_RECEIVER_BEGIN_NOT_PASS")
  Lean.logInfo "SourcePairingSlide_RAW_PAIRING_RECEIVER_BEGIN_NOT_PASS"

/-- The tiny slide parameter is chosen internally; arbitrary allowed SOURCE
sizes are reached by the already constructed all-loop size homotopy. -/
theorem sourcePairingAt_of_raw_and_oppositeSide
    (hm2 : 2 ≤ m) (hraw : ActualPairingRealizationGoal)
    (δ : ℝ) (hδ : 0 < δ) (hSep : OppositeSideSeparationAt m hm δ)
    {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b)
    (ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) :
    sourceCandidatePairing m hm (loopClassZ α) (loopClassZ β) =
      gaussCoordinate (actualSourcePositiveLoopGaussMap m hm α β ε hε) := by
  let η := min (TargetPushOffSeparation.separationWidth m hm) δ / 2
  have hηpos : 0 < η := half_pos (lt_min (TargetPushOffSeparation.separationWidth_pos m hm) hδ)
  have hηw : η < TargetPushOffSeparation.separationWidth m hm := by
    have hmin := min_le_left (TargetPushOffSeparation.separationWidth m hm) δ
    dsimp [η] at *
    linarith
  have hηδ : η < δ := by
    have hmin := min_le_right (TargetPushOffSeparation.separationWidth m hm) δ
    dsimp [η] at *
    linarith
  have hη : η ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm) := ⟨hηpos, hηw⟩
  obtain ⟨G, hG, hPair⟩ := hraw m hm hm2 b a β α η hη
  rw [sourceCandidatePairing_swap]
  exact hPair.trans
    ((sourceGaussCoordinate_eq_raw_swapped m hm α β δ η hη hηδ hSep G hG).symm.trans
      (sourceGaussCoordinate_size_independent m hm α β η ε hη hε))



/- Private current-context typed Data and whole-RHS readback only.
   Public original Prop contracts and Data values remain unchanged.
   Prop-valued definitions below are not proofs of their defined goals. -/

private def data_OppositeSideSeparationAt_type :
    ∀ (m : ℕ) (hm : 0 < m) (δ : ℝ),
    Prop :=
  @OppositeSideSeparationAt

private theorem data_OppositeSideSeparationAt_value :
    data_OppositeSideSeparationAt_type =
      (fun (m : ℕ) (hm : 0 < m) (δ : ℝ) =>
        ∀ (p q : PositiveCarrier m hm) (s t : ℝ),
            |s| < δ → |t| < δ → 0 ≤ s → t ≤ 0 → t < s →
              rawNormalOffset m hm s p ≠ rawNormalOffset m hm t q) := rfl

private def data_slidingDifference_type :
    ∀ (m : ℕ) (hm : 0 < m) {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ),
    C(unitInterval × Torus, TargetLinkingGaussMap.E3) :=
  @slidingDifference

private theorem data_slidingDifference_value :
    data_slidingDifference_type =
      (fun (m : ℕ) (hm : 0 < m) =>
        letI : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
        letI : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm
        fun {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b) (ε : ℝ) =>
          {
            toFun z :=
              r3ToE3 (rawNormalOffset m hm (-((z.1 : ℝ) * ε)) (closedLoopMap β z.2.2)) -
                r3ToE3 (rawNormalOffset m hm ((1 - (z.1 : ℝ)) * ε) (closedLoopMap α z.2.1))
            continuous_toFun := by
              have htβ : Continuous (fun z : unitInterval × Torus => -((z.1 : ℝ) * ε)) := by
                fun_prop
              have htα : Continuous (fun z : unitInterval × Torus => (1 - (z.1 : ℝ)) * ε) := by
                fun_prop
              have hβ : Continuous (fun z : unitInterval × Torus => closedLoopMap β z.2.2) :=
                (closedLoopMap β).continuous.comp (continuous_snd.comp continuous_snd)
              have hα : Continuous (fun z : unitInterval × Torus => closedLoopMap α z.2.1) :=
                (closedLoopMap α).continuous.comp (continuous_fst.comp continuous_snd)
              exact (r3ToE3.continuous.comp
                ((rawNormalOffset_joint_contMDiff m hm).continuous.comp (htβ.prodMk hβ))).sub
                (r3ToE3.continuous.comp
                  ((rawNormalOffset_joint_contMDiff m hm).continuous.comp (htα.prodMk hα)))
          }) := rfl

private def data_sourceSlidingHomotopy_type :
    ∀ (m : ℕ) (hm : 0 < m) {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b)
        (δ ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
        (hεδ : ε < δ) (hSep : OppositeSideSeparationAt m hm δ)
        (G : C(Torus, Sphere2)) (hG : IsActualLoopGaussMap m hm β α ε G),
    (actualSourcePositiveLoopGaussMap m hm α β ε hε).Homotopy
          ((sphereAntipodal (E := TargetLinkingGaussMap.E3)).comp (G.comp torusSwap)) :=
  @sourceSlidingHomotopy

private theorem data_sourceSlidingHomotopy_value :
    data_sourceSlidingHomotopy_type =
      (fun (m : ℕ) (hm : 0 < m) =>
        letI : ChartedSpace NativeHalfSpace (PositiveCarrier m hm) := positiveChartedSpace m hm
        letI : IsManifold (𝓡∂ 2) ∞ (PositiveCarrier m hm) := positive_isManifold m hm
        fun {a b : PositiveCarrier m hm} (α : Path a a) (β : Path b b)
          (δ ε : ℝ) (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm))
          (hεδ : ε < δ) (hSep : OppositeSideSeparationAt m hm δ)
          (G : C(Torus, Sphere2)) (hG : IsActualLoopGaussMap m hm β α ε G) =>
          {
            toContinuousMap := normalizeMap (slidingDifference m hm α β ε)
              (slidingDifference_ne_zero m hm α β δ ε hε.1 hεδ hSep)
            map_zero_left q := by
              apply Subtype.ext
              change ‖slidingDifference m hm α β ε (0, q)‖⁻¹ •
                  slidingDifference m hm α β ε (0, q) =
                ‖sourceLoopGaussDifference m hm α β ε q‖⁻¹ • sourceLoopGaussDifference m hm α β ε q
              rw [slidingDifference_zero]
            map_one_left q := by
              apply Subtype.ext
              change ‖slidingDifference m hm α β ε (1, q)‖⁻¹ •
                  slidingDifference m hm α β ε (1, q) = -(G (torusSwap q) : TargetLinkingGaussMap.E3)
              rw [slidingDifference_one, hG, norm_neg, smul_neg]
          }) := rfl


/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourcePairingSlide.LAST.txt" "SourcePairingSlide_DATA_READBACKS_DONE_NOT_PASS")
  Lean.logInfo "SourcePairingSlide_DATA_READBACKS_DONE_NOT_PASS"



/- Current-context boundary only; marker is not proof PASS. -/
run_cmd do
  liftM (IO.FS.createDirAll "temp")
  liftM (IO.FS.writeFile "temp/SourcePairingSlide.LAST.txt" "SourcePairingSlide_SOURCE_EOF_NOT_PASS")
  Lean.logInfo "SourcePairingSlide_SOURCE_EOF_NOT_PASS"

end KnotHolonomy.ContractRevision20261024.SourcePairingSlide
