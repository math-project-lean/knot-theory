import KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative
import KnotHolonomy.ProofExecution20261113.OriginalFixedRoundSphereSmallCurvatureHasItsTrueGlobalGaugeAndSignedChernSimons
import KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalLogAnnulusHasItsActualSignedChernSimonsStokes

noncomputable section
open Set Filter MeasureTheory Matrix Manifold CategoryTheory DifferentialGeometry.Topology
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Unknotting.KnotType (S3)
open KnotHolonomy.Dots.Development.SphereIntegration (E4 sphereSurfaceMeasure)
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (V MetricField)
open OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau
  (nativeObservedEnergyDensity nativeCutoffEnergyDensity)
open OriginalAffineWeakConnectionEntersItsActualCoulombGraph (OriginalNativeAffineWeakRows)
open OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature
  (originalF trace3 frame4)
open OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature (actualNativePulledOneForm)
open OriginalSmallCurvatureOnTheFixedNativeRoundSphereHasItsTwoLocalGauges (actualRoundCurvatureMass)
open OriginalNativeGaugeCubicHasItsActualNegativeIntegralDegree (atPhysical gaugeRead)
open OriginalNativeWeakSphereGaugeCubicReadsItsActualIntegralDegree (HasOriginalNativeGaugeRows)
open OriginalSamePhysicalResidualHasItsActualLogShellAlternative.ShellSupport
  (actualLogCoreRing actualClippedUnitLogShell)
open OriginalSamePhysicalResidualHasItsActualLogShellAlternative.PhysicalSupport
  (ActualRawPhysicalLogShellDecision ActualUniformSmallFixedWidthLogShellBranch ActualRawLargeUnitLogShellBranch)
open OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod (sameLogAnnulus sameLogRead sameStokesIntegrand)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod (ambientConnNativeRead)
open B2812ActualWeakMixedSphereAlgebra
  (weakMixedTangentConnection weakMixedTangentCurvature weakMixedCSDensity)
open scoped ENNReal NNReal ContDiff Manifold BigOperators InnerProductSpace Matrix.Norms.Elementwise _root_.Topology
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps

local notation "Mat" => KnotHolonomy.Analysis.SU2AngularConnection.Matrix2

/-- An actual smooth representative is needed only on the open physical ring.
This is an identification of a representative and its derivative in one fixed physical chart,
not a second gauge, a pointwise choice of the original weak rows, or an endpoint assumption. -/
def SameOriginalSmoothNeckRead (c : E4) (a R : ℝ)
    (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (O : Set E4) (B : Fin 4 → E4 → V) : Prop :=
  IsOpen O ∧ actualLogCoreRing c a R ⊆ O ∧
  (∀ i, ContDiffOn ℝ ∞ (B i) O) ∧
  (∀ i, A i =ᵐ[(volume : Measure E4).restrict (actualLogCoreRing c a R)] B i) ∧
  (∀ i j, J i j =ᵐ[(volume : Measure E4).restrict (actualLogCoreRing c a R)]
    fun x => fderiv ℝ (B j) x (S4StereographicMetric.basis i))

/-- The two omitted pieces of this very physical ring; the null bounding spheres are not
moved. Half-open caps avoid ignoring any mass before absolute continuity is used. -/
def actualLeftClippedEndCap (c : E4) (a R t : ℝ) : Set E4 :=
  actualLogCoreRing c a R ∩ {x | dist x c ≤ Real.exp t}

def actualRightClippedEndCap (c : E4) (a R t : ℝ) : Set E4 :=
  actualLogCoreRing c a R ∩ {x | Real.exp t ≤ dist x c}

def actualNativeMatrixNeck (B : Fin 4 → E4 → V) : Fin 4 → E4 → Mat :=
  fun i x => matrixRead (B i x)

/-- The signed coefficient of the original curvature exterior square in the original ordered
E4 coordinates. It is not the positive action density. -/
def actualOriginalSignedNativeNeckDensity (B : Fin 4 → E4 → V)
    (P : Fin 4 → Fin 4 → E4 → V) (x : E4) : ℝ :=
  let F := fun i j => matrixRead (originalF B P x i j)
  (2 * (Matrix.trace (F 0 1 * F 2 3 - F 0 2 * F 1 3 + F 0 3 * F 1 2)).re) /
    (8 * Real.pi ^ 2)

/-- The same genuine global weak B2827 gauge, on a single physically selected upstairs sphere. -/
def SameGoodSphereHasItsWeakActualPeriod (c : E4) (r : ℝ)
    (B : Fin 4 → E4 → V) (k : ℤ) (δ C : ℝ) : Prop :=
  ∃ (h : E4 → Mat) (D : Fin 3 → S3 → E4)
    (Q : Fin 3 → Fin 3 → S3 → E4) (f : C(S3,S3)),
    ContinuousOn h ((atPhysical c r) '' (Metric.sphere (0 : E4) 1)) ∧
    (∀ p : S3, h (atPhysical c r (p : E4)) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
    (∀ i, MemLp (D i) 4 sphereSurfaceMeasure) ∧
    (∀ i j, MemLp (Q i j) 2 sphereSurfaceMeasure) ∧
    HasOriginalNativeGaugeRows (fun p => gaugeRead c r h p) D ∧
    (∀ j, HasOriginalNativeGaugeRows (D j) (fun i => Q i j)) ∧
    (∀ p : S3, (f p : E4) = gaugeRead c r h p) ∧
    integralSingularHomologyMap 3 f = k •
      (LinearMap.id : integralSingularHomology 3 S3 →ₗ[ℤ] integralSingularHomology 3 S3) ∧
    let M := actualNativeMatrixNeck B
    let b := weakMixedTangentConnection c r M h D
    let F := weakMixedTangentCurvature c r M h
    (∀ i, MemLp (b i) 4 sphereSurfaceMeasure) ∧
    (∀ i j, MemLp (F i j) 2 sphereSurfaceMeasure) ∧
    Integrable (weakMixedCSDensity b F) sphereSurfaceMeasure ∧
    (∫ p, weakMixedCSDensity b F p ∂sphereSurfaceMeasure) -
      ambientConnNativeRead c r M = -(k : ℝ) ∧
    |ambientConnNativeRead c r M - (k : ℝ)| ≤ C * (576 * δ)

/-- The predecessor uses the least K=L+2: L+1 complete cells and one possibly clipped one. -/
def SameActualSelectedNeckPeriodStage (c : E4) (a R : ℝ) (μ : FiniteMeasure E4)
    (L : ℕ) (mass : ℝ≥0∞) (B : Fin 4 → E4 → V) (Cg C Cj : ℝ) : Prop :=
  let P := fun i j x => fderiv ℝ (B j) x (S4StereographicMetric.basis i)
  let δ := Cg * mass.toReal
  let M := actualNativeMatrixNeck B
  ∃ (t : Fin (L + 1) → ℝ) (k : Fin (L + 1) → ℤ),
    (∀ i, t i ∈ Ioo (a + (i.val : ℝ)) (a + (i.val : ℝ)+1)) ∧ StrictMono t ∧
    (∀ p : S3, frame4 p 0 = (p : E4) ∧
      (∀ i j : Fin 4, ⟪frame4 p i, frame4 p j⟫_ℝ = if i = j then 1 else 0) ∧
      (Matrix.of (fun i j : Fin 4 => (frame4 p j) i) : Matrix (Fin 4) (Fin 4) ℝ).det = 1) ∧
    (∀ i, 0 < Real.exp (t i) ∧ Real.exp (t i) < R ∧
      (∫⁻ p, ENNReal.ofReal (trace3 c B P (Real.exp (t i)) p) ∂sphereSurfaceMeasure) =
        actualRoundCurvatureMass (actualNativePulledOneForm c (Real.exp (t i)) B) ∧
      actualRoundCurvatureMass (actualNativePulledOneForm c (Real.exp (t i)) B) ≤
        ENNReal.ofReal (576 * δ)) ∧
    (∀ i : Fin L, 1 < Real.exp (t i.succ) / Real.exp (t i.castSucc) ∧
      Real.exp (t i.succ) / Real.exp (t i.castSucc) < Real.exp 2) ∧
    (∀ i, SameGoodSphereHasItsWeakActualPeriod c (Real.exp (t i)) B (k i) δ C) ∧
    (∀ i : Fin L, |sameLogRead c M (t i.succ) - sameLogRead c M (t i.castSucc)| ≤
      (Cj / (8 * Real.pi ^ 2)) * (2 * mass.toReal)) ∧
    (∀ i, k i = k 0) ∧
    |sameLogRead c M (t (Fin.last L)) - sameLogRead c M (t 0)| ≤ 1152 * C * δ ∧
    (μ : Measure E4) (actualLeftClippedEndCap c a R (t 0)) ≤ mass ∧
    (μ : Measure E4) (actualRightClippedEndCap c a R (t (Fin.last L))) ≤ 2 * mass ∧
    (μ : Measure E4) (actualLeftClippedEndCap c a R (t 0)) +
      (μ : Measure E4) (actualRightClippedEndCap c a R (t (Fin.last L))) ≤ 3 * mass ∧
    let middle := sameLogAnnulus c (t 0) (t (Fin.last L))
    IntegrableOn (actualOriginalSignedNativeNeckDensity B P) middle ∧
    EqOn (sameStokesIntegrand M) (actualOriginalSignedNativeNeckDensity B P) middle ∧
    sameLogRead c M (t (Fin.last L)) - sameLogRead c M (t 0) =
      ∫ x in middle, actualOriginalSignedNativeNeckDensity B P x

/-- Read the B2826 decision *as returned*, preserving its least K, real physical measure,
and its unmodified punctured large-cell alternative. The smooth-input row is stage-local
and used only after the uniform-small branch is chosen. -/
def ExpectedWholeB2842 : Prop :=
  ∀ (K₀ U : Set E4) (θ : E4 → ℝ) (g : MetricField),
    IsCompact K₀ → U ⊆ K₀ → (∀ x ∈ U, θ x = 1) →
    (∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀) →
    (∀ x ∈ K₀, (g x).PosDef) →
    ∃ ε C Cg Cj : ℝ, 0 < ε ∧ 0 < C ∧ 1 ≤ Cg ∧ 0 < Cj ∧
      ∀ (A : ℕ → Fin 4 → E4 → V) (J : ℕ → Fin 4 → Fin 4 → E4 → V)
        (m : ℕ → FiniteMeasure E4) (c : ℕ → E4) (r R : ℕ → ℝ),
        let raw := fun j => nativeObservedEnergyDensity g (A j) (J j)
        let cutoff := fun j => nativeCutoffEnergyDensity K₀ θ g (A j) (J j)
        (∀ j, 0 < r j ∧ r j < R j) →
        ActualRawPhysicalLogShellDecision U raw cutoff m c r R →
        ∃ K : ℕ → ℕ,
          let a := fun j => Real.log (r j)
          let M := fun j => ⨆ i : Fin (K j),
            (m j : Measure E4) (actualClippedUnitLogShell (c j) (a j) (R j) i.val)
          Tendsto K atTop atTop ∧
          (∀ j, 0 < K j ∧ Real.exp (a j+((K j-1 : ℕ) : ℝ)) < R j ∧
            R j ≤ Real.exp (a j+(K j : ℝ)) ∧ M j ≠ ⊤) ∧
          (∀ j (L : ℕ), K j = L+2 →
            ∀ (t : Fin (L+1) → ℝ),
              (∀ i, t i ∈ Ioo (a j + (i.val : ℝ)) (a j + (i.val : ℝ)+1)) →
              (m j : Measure E4) (actualLeftClippedEndCap (c j) (a j) (R j) (t 0)) ≤ M j ∧
              (m j : Measure E4) (actualRightClippedEndCap (c j) (a j) (R j) (t (Fin.last L))) ≤ 2 * M j ∧
              (m j : Measure E4) (actualLeftClippedEndCap (c j) (a j) (R j) (t 0)) +
                (m j : Measure E4) (actualRightClippedEndCap (c j) (a j) (R j) (t (Fin.last L))) ≤ 3 * M j) ∧
          (ActualRawLargeUnitLogShellBranch raw m c r R K ∨
            (ActualUniformSmallFixedWidthLogShellBranch m c r R M ∧
              ∀ᶠ j in atTop,
                ∀ (O : Set E4) (B : Fin 4 → E4 → V),
                  SameOriginalSmoothNeckRead (c j) (a j) (R j) (A j) (J j) O B →
                  ∃ L : ℕ, 0 < L ∧ K j = L+2 ∧
                    SameActualSelectedNeckPeriodStage (c j) (a j) (R j) (m j) L (M j) B Cg C Cj))

set_option maxRecDepth 8192
set_option maxHeartbeats 650000

open scoped Kronecker Matrix.Norms.Elementwise
open private continuous_inverse_on_actual_compact native_raw_energy_nonnegative from
  KnotHolonomy.ProofExecution20261113.OriginalNativeCurvatureObservationsFeedTheirActualInnerPlateau

private abbrev PairSlots := Fin 4 × Fin 4
private abbrev RealTwoArray := EuclideanSpace ℝ PairSlots

private def nativeCompactDensityFactor (g : MetricField) (x : E4) : ℝ :=
  Real.sqrt (g x).det

private def nativeCompactTwoGram (g : MetricField) (x : E4) :
    Matrix PairSlots PairSlots ℝ :=
  (g x)⁻¹ ⊗ₖ (g x)⁻¹

private def originalNativeScalarWeightedQuadratic (g : MetricField) (x : E4)
    (v : RealTwoArray) : ℝ :=
  nativeCompactDensityFactor g x * dotProduct v.ofLp (nativeCompactTwoGram g x *ᵥ v.ofLp)

private theorem originalNativeScalarWeightedQuadratic_entries (g : MetricField)
    (x : E4) (v : RealTwoArray) :
    originalNativeScalarWeightedQuadratic g x v =
      nativeCompactDensityFactor g x *
        (∑ a : PairSlots, ∑ b : PairSlots,
          ((((g x)⁻¹) a.1 b.1) * (((g x)⁻¹) a.2 b.2)) * (v a * v b)) := by
  unfold originalNativeScalarWeightedQuadratic
  congr 1
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, nativeCompactTwoGram]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.kroneckerMap_apply]
  ring

private theorem originalNativeScalarWeightedQuadratic_positive (g : MetricField) (x : E4)
    (h : (g x).PosDef) (v : RealTwoArray) (hv : v ≠ 0) :
    0 < originalNativeScalarWeightedQuadratic g x v := by
  have hTensor : (nativeCompactTwoGram g x).PosDef := h.inv.kronecker h.inv
  exact mul_pos (Real.sqrt_pos.mpr h.det_pos)
    (hTensor.dotProduct_mulVec_pos
      (fun hzero => hv (WithLp.ofLp_injective 2 hzero)))

private theorem originalNativeScalarWeightedQuadratic_continuousOn
    (K₀ : Set E4) (g : MetricField)
    (hg : ∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀)
    (hp : ∀ x ∈ K₀, (g x).PosDef) (S : Set RealTwoArray) :
    ContinuousOn (fun w : E4 × RealTwoArray =>
      originalNativeScalarWeightedQuadratic g w.1 w.2) (K₀ ×ˢ S) := by
  have hGram : ContinuousOn g K₀ := continuousOn_pi.2 fun i => continuousOn_pi.2 (hg i)
  have hInv := continuous_inverse_on_actual_compact hGram hp
  have hEntry (i j : Fin 4) : ContinuousOn
      (fun w : E4 × RealTwoArray => ((g w.1)⁻¹) i j) (K₀ ×ˢ S) :=
    ((continuous_id.matrix_elem i j).comp_continuousOn' hInv).comp
      continuousOn_fst (fun w hw => hw.1)
  have hDensity : ContinuousOn (nativeCompactDensityFactor g) K₀ :=
    Real.continuous_sqrt.comp_continuousOn' (continuous_id.matrix_det.comp_continuousOn' hGram)
  have hCoord (i : PairSlots) : ContinuousOn (fun w : E4 × RealTwoArray => w.2 i) (K₀ ×ˢ S) :=
    ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
  simp_rw [originalNativeScalarWeightedQuadratic_entries]
  apply (hDensity.comp continuousOn_fst (fun w hw => hw.1)).mul
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((hEntry i.1 j.1).mul (hEntry i.2 j.2)).mul ((hCoord i).mul (hCoord j))

private theorem originalNativeScalarWeightedQuadratic_smul (g : MetricField)
    (x : E4) (t : ℝ) (v : RealTwoArray) :
    originalNativeScalarWeightedQuadratic g x (t • v) =
      t^2 * originalNativeScalarWeightedQuadratic g x v := by
  simp only [originalNativeScalarWeightedQuadratic_entries]
  have hScale :
      (∑ a : PairSlots, ∑ b : PairSlots,
        ((((g x)⁻¹) a.1 b.1) * (((g x)⁻¹) a.2 b.2)) * ((t • v : RealTwoArray) a * (t • v : RealTwoArray) b)) =
      t^2 * (∑ a : PairSlots, ∑ b : PairSlots,
        ((((g x)⁻¹) a.1 b.1) * (((g x)⁻¹) a.2 b.2)) * (v a * v b)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hScale]
  ring

-- Keep the actual minimum problem on the compact unit sphere. The
-- homogeneity step below is a separate equality, not a tactic normalization
-- of the nested metric and Kronecker expressions in the minimizing proof.
private theorem originalCompactMetric_uniform_scalar_unit_lower
    (K₀ : Set E4) (g : MetricField) (hK : IsCompact K₀) (hne : K₀.Nonempty)
    (hg : ∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀)
    (hp : ∀ x ∈ K₀, (g x).PosDef) :
    ∃ ell : ℝ, 0 < ell ∧ ∀ x ∈ K₀, ∀ w : RealTwoArray, ‖w‖ = 1 →
      ell ≤ originalNativeScalarWeightedQuadratic g x w := by
  classical
  obtain ⟨x₀,hx₀⟩ := hne
  let T : Set RealTwoArray := Metric.sphere 0 1
  let e : RealTwoArray := EuclideanSpace.single ((0,0) : PairSlots) (1 : ℝ)
  have he : e ∈ T := by simp [T,e]
  have hKT : IsCompact (K₀ ×ˢ T) := hK.prod (isCompact_sphere 0 1)
  obtain ⟨⟨x₁,w₁⟩,h₁,hmin⟩ := hKT.exists_isMinOn ⟨(x₀,e),hx₀,he⟩
    (originalNativeScalarWeightedQuadratic_continuousOn K₀ g hg hp T)
  have hw₁ : w₁ ≠ 0 := by
    intro heq
    have hnorm : ‖w₁‖ = 1 := by simpa only [T,Metric.mem_sphere,dist_zero_right] using h₁.2
    simp [heq] at hnorm
  let ell := originalNativeScalarWeightedQuadratic g x₁ w₁
  have hell : 0 < ell := originalNativeScalarWeightedQuadratic_positive g x₁ (hp _ h₁.1) w₁ hw₁
  have hBound (x : E4) (hx : x ∈ K₀) (w : RealTwoArray) (hw : ‖w‖ = 1) :
      ell ≤ originalNativeScalarWeightedQuadratic g x w := by
    have hwT : w ∈ T := by simpa only [T,Metric.mem_sphere,dist_zero_right] using hw
    have hxw : (x,w) ∈ K₀ ×ˢ T := ⟨hx,hwT⟩
    exact hmin hxw
  exact ⟨ell,hell,hBound⟩

private theorem native_real_two_scalar_bound_from_unit
    (Q : RealTwoArray → ℝ) (ell : ℝ) (h0 : Q 0 = 0)
    (hscale : ∀ (t : ℝ) (w : RealTwoArray), Q (t • w) = t^2 * Q w)
    (hunit : ∀ w : RealTwoArray, ‖w‖ = 1 → ell ≤ Q w) (w : RealTwoArray) :
    ell * ‖w‖^2 ≤ Q w := by
  by_cases hw : w = 0
  · simp [hw,h0]
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let v : RealTwoArray := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    change ‖‖w‖⁻¹ • w‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  have hr : ‖w‖ • v = w := by
    change ‖w‖ • (‖w‖⁻¹ • w) = w
    rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  calc
    ell * ‖w‖^2 = ‖w‖^2 * ell := mul_comm _ _
    _ ≤ ‖w‖^2 * Q v := mul_le_mul_of_nonneg_left (hunit v hv) (sq_nonneg _)
    _ = Q (‖w‖ • v) := (hscale ‖w‖ v).symm
    _ = Q w := congrArg Q hr

/-- One fixed compact physical metric; no independently normalized moving chart. -/
private theorem originalCompactMetric_uniform_scalar_two_coercive
    (K₀ : Set E4) (g : MetricField) (hK : IsCompact K₀)
    (hg : ∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀)
    (hp : ∀ x ∈ K₀, (g x).PosDef) :
    ∃ ell : ℝ, 0 < ell ∧ ∀ x ∈ K₀, ∀ w : RealTwoArray,
      ell * ‖w‖ ^ 2 ≤ originalNativeScalarWeightedQuadratic g x w := by
  classical
  by_cases hne : K₀.Nonempty
  · obtain ⟨ell,hell,hu⟩ := originalCompactMetric_uniform_scalar_unit_lower K₀ g hK hne hg hp
    refine ⟨ell,hell,?_⟩
    intro x hx w
    let Q := originalNativeScalarWeightedQuadratic g x
    have h0 : Q 0 = 0 := by
      simp [Q,originalNativeScalarWeightedQuadratic,dotProduct]
    exact native_real_two_scalar_bound_from_unit Q ell h0
      (originalNativeScalarWeightedQuadratic_smul g x) (hu x hx) w
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx w
    exact (hne ⟨x,hx⟩).elim

private theorem originalRealColorInner_eq
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V) (u w : V) :
    inner ℝ u w = ∑ j : Fin m, b.repr u j * b.repr w j := by
  rw [← b.repr.inner_map_map u w,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [RCLike.inner_apply,mul_comm]

private def originalRealTwoColor
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (F : Fin 4 → Fin 4 → V) (k : Fin m) : RealTwoArray :=
  WithLp.toLp 2 (fun a : PairSlots => b.repr (F a.1 a.2) k)

private theorem originalNativeTwoSquare_sums_its_same_colors
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (F : Fin 4 → Fin 4 → V) :
    _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare F = (1/2:ℝ) * ∑ k : Fin m, ‖originalRealTwoColor b F k‖^2 := by
  unfold _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare
  congr 1
  symm
  simp only [originalRealTwoColor, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← real_inner_self_eq_norm_sq, originalRealColorInner_eq b]
  apply Finset.sum_congr rfl
  intro k _
  let y : ℝ := b.repr (F i j) k
  change y^2 = y*y
  exact pow_two y

private theorem originalNativeWeightedTwoSquare_sums_its_same_colors
    {m : ℕ} (b : OrthonormalBasis (Fin m) ℝ V)
    (g : MetricField) (x : E4) (F : Fin 4 → Fin 4 → V) :
    nativeCompactDensityFactor g x * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (g x)⁻¹ F =
      (1/2:ℝ) * ∑ k : Fin m,
        originalNativeScalarWeightedQuadratic g x (originalRealTwoColor b F k) := by
  let d := nativeCompactDensityFactor g x
  let H := (g x)⁻¹
  let t (i j : PairSlots) (k : Fin m) : ℝ :=
    (H i.1 j.1 * H i.2 j.2) *
      (b.repr (F i.1 i.2) k * b.repr (F j.1 j.2) k)
  have hLeft : _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (g x)⁻¹ F =
      (1/2:ℝ) * ∑ i : PairSlots, ∑ j : PairSlots, ∑ k : Fin m, t i j k := by
    unfold _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare
    simp only [Fintype.sum_prod_type,t,H,originalRealColorInner_eq b,Finset.mul_sum]
  have hRight (k : Fin m) :
      originalNativeScalarWeightedQuadratic g x (originalRealTwoColor b F k) =
        d * ∑ i : PairSlots, ∑ j : PairSlots, t i j k := by
    simp [originalNativeScalarWeightedQuadratic_entries, d, t, H, originalRealTwoColor]
  rw [hLeft]
  simp_rw [hRight]
  rw [← Finset.mul_sum]
  have hSwap : (∑ k : Fin m, ∑ i : PairSlots, ∑ j : PairSlots, t i j k) =
      ∑ i : PairSlots, ∑ j : PairSlots, ∑ k : Fin m, t i j k := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  rw [hSwap]
  change d * ((1/2:ℝ) * _) = (1/2:ℝ) * (d * _)
  ring

private theorem originalCompactMetric_uniform_curvature_bound
    (K₀ : Set E4) (g : MetricField) (hK : IsCompact K₀)
    (hg : ∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀)
    (hp : ∀ x ∈ K₀, (g x).PosDef) :
    ∃ Cg : ℝ, 1 ≤ Cg ∧ ∀ x ∈ K₀,
      ∀ (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V),
      _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (originalF A J x) ≤ 4 * Cg * nativeObservedEnergyDensity g A J x := by
  obtain ⟨ell,hell,hscalar⟩ := originalCompactMetric_uniform_scalar_two_coercive K₀ g hK hg hp
  let m := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin m) ℝ V := stdOrthonormalBasis ℝ V
  let Cg : ℝ := max 1 (1 / (4 * ell))
  refine ⟨Cg,le_max_left _ _,?_⟩
  intro x hx A J
  let F := originalF A J x
  have hcn : 0 ≤ _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare F := by
    unfold _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare
    positivity
  have hsum := Finset.sum_le_sum (s := Finset.univ) <|
    fun (k : Fin m) _ => hscalar x hx (originalRealTwoColor b F k)
  have hco : ell * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare F ≤
      nativeCompactDensityFactor g x * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (g x)⁻¹ F := by
    rw [originalNativeTwoSquare_sums_its_same_colors b,
      originalNativeWeightedTwoSquare_sums_its_same_colors b]
    rw [← Finset.mul_sum] at hsum
    calc
      _ = (1/2:ℝ) * (ell * ∑ k : Fin m, ‖originalRealTwoColor b F k‖^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)
  have hd : 0 < nativeCompactDensityFactor g x := Real.sqrt_pos.mpr (hp x hx).det_pos
  have hm : 0 ≤ _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (g x)⁻¹ F := by
    by_contra! hneg
    have hprod : 0 ≤ nativeCompactDensityFactor g x *
        _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (g x)⁻¹ F :=
      (mul_nonneg hell.le hcn).trans hco
    exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hd hneg)
  have hr : nativeObservedEnergyDensity g A J x =
      nativeCompactDensityFactor g x * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (g x)⁻¹ F := by
    change nativeCompactDensityFactor g x * (Real.sqrt (_root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (g x)⁻¹ F))^2 = _
    rw [Real.sq_sqrt hm]
  have hraw : 0 ≤ nativeObservedEnergyDensity g A J x := by rw [hr]; positivity
  calc
    _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare F ≤ nativeObservedEnergyDensity g A J x / ell := by
      apply (le_div_iff₀ hell).2
      rw [mul_comm,hr]
      exact hco
    _ = 4 * (1 / (4 * ell)) * nativeObservedEnergyDensity g A J x := by
      field_simp
    _ ≤ _ := by
      gcongr
      exact le_max_right _ _

open private actual_shell_measurable actual_shell_inside_ring exp_nat_succ from
  KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative

private theorem actual_core_ring_open (c : E4) (a R : ℝ) :
    IsOpen (actualLogCoreRing c a R) :=
  isOpen_lt continuous_const (continuous_id.dist continuous_const) |>.inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

private theorem same_actual_clip_shell_bounded_by_grid_max
    (c : E4) (a R : ℝ) (m : Measure E4) (K : ℕ)
    (hK : R ≤ Real.exp (a + (K : ℝ))) (k : ℕ) :
    m (actualClippedUnitLogShell c a R k) ≤
      ⨆ i : Fin K, m (actualClippedUnitLogShell c a R i.val) := by
  by_cases hk : k < K
  · exact le_iSup (fun i : Fin K => m (actualClippedUnitLogShell c a R i.val)) ⟨k,hk⟩
  · have hk' : K ≤ k := Nat.le_of_not_gt hk
    have e : actualClippedUnitLogShell c a R k = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hn : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'
      have ha : a + (K : ℝ) ≤ a + (k : ℝ) := by linarith
      have h : Real.exp (a + (K : ℝ)) ≤ Real.exp (a + (k : ℝ)) := Real.exp_le_exp.mpr ha
      exact (not_lt_of_ge ((hK.trans h).trans hx.1.le)) hx.2.2
    rw [e, measure_empty]
    exact bot_le

private theorem actual_minimum_grid_has_its_omitted_cap_mass
    (c : E4) (a R : ℝ) (μ : Measure E4) (L : ℕ) (t : Fin (L+1) → ℝ)
    (hR : R ≤ Real.exp (a + ((L+2 : ℕ) : ℝ)))
    (ht : ∀ i, t i ∈ Ioo (a + (i.val : ℝ)) (a + (i.val : ℝ)+1)) :
    let M := ⨆ i : Fin (L+2), μ (actualClippedUnitLogShell c a R i.val)
    μ (actualLeftClippedEndCap c a R (t 0)) ≤ M ∧
    μ (actualRightClippedEndCap c a R (t (Fin.last L))) ≤ 2 * M ∧
    μ (actualLeftClippedEndCap c a R (t 0)) +
      μ (actualRightClippedEndCap c a R (t (Fin.last L))) ≤ 3 * M := by
  intro M
  have hShell (i : ℕ) : μ (actualClippedUnitLogShell c a R i) ≤ M :=
    same_actual_clip_shell_bounded_by_grid_max c a R μ (L+2) hR i
  have hLeft : actualLeftClippedEndCap c a R (t 0) ⊆ actualClippedUnitLogShell c a R 0 := by
    intro x hx
    have hu := (Real.exp_lt_exp.mpr (ht 0).2).le
    exact ⟨by simpa using hx.1.1, hx.2.trans hu, hx.1.2⟩
  have hRight : actualRightClippedEndCap c a R (t (Fin.last L)) ⊆
      actualClippedUnitLogShell c a R L ∪ actualClippedUnitLogShell c a R (L+1) := by
    intro x hx
    have ha : Real.exp (a + (L : ℝ)) < dist x c :=
      (Real.exp_lt_exp.mpr (ht (Fin.last L)).1).trans_le hx.2
    by_cases h : dist x c ≤ Real.exp (a + (L : ℝ)+1)
    · exact Or.inl ⟨ha,h,hx.1.2⟩
    · apply Or.inr
      refine ⟨?_,?_,hx.1.2⟩
      · rw [← exp_nat_succ]; exact lt_of_not_ge h
      · rw [exp_nat_succ, show L+1+1 = L+2 by omega]
        exact hx.1.2.le.trans hR
  have hl : μ (actualLeftClippedEndCap c a R (t 0)) ≤ M :=
    (measure_mono hLeft).trans (hShell 0)
  have hr : μ (actualRightClippedEndCap c a R (t (Fin.last L))) ≤ 2 * M := by
    calc
      _ ≤ μ (actualClippedUnitLogShell c a R L ∪ actualClippedUnitLogShell c a R (L+1)) :=
        measure_mono hRight
      _ ≤ μ (actualClippedUnitLogShell c a R L) + μ (actualClippedUnitLogShell c a R (L+1)) :=
        measure_union_le _ _
      _ ≤ M + M := add_le_add (hShell L) (hShell (L+1))
      _ = _ := (two_mul M).symm
  refine ⟨hl,hr,(add_le_add hl hr).trans_eq ?_⟩
  calc
    M + 2 * M = 1 * M + 2 * M := by rw [one_mul]
    _ = (1+2) * M := (add_mul _ _ _).symm
    _ = 3 * M := by norm_num

open private actualB2811AdjointMatrixReadCLM actualB2811AdjointMatrixReadCLM_apply from
  KnotHolonomy.ProofExecution20261113.OriginalFixedRoundCapGaugesHaveTheirActualAlignedOverlap

-- The real scalar normed-space structure on the same entrywise matrix norm,
-- exactly as used by the original B2827 physical matrix-gauge construction.
local instance : NormedSpace ℝ (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (NormedSpace ℝ (Fin 2 → Fin 2 → ℂ))

private theorem same_actual_adj_read_is_smooth_on_physical_collar
    (B : Fin 4 → E4 → V) {O : Set E4}
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O) (i : Fin 4) :
    ContDiffOn ℝ ∞ (actualNativeMatrixNeck B i) O := by
  have he : actualNativeMatrixNeck B i = actualB2811AdjointMatrixReadCLM ∘ B i :=
    funext fun x => (actualB2811AdjointMatrixReadCLM_apply _).symm
  rw [he]
  exact actualB2811AdjointMatrixReadCLM.contDiff.comp_contDiffOn (hB i)

private theorem same_actual_adj_read_fderiv_on_physical_collar
    (B : Fin 4 → E4 → V) {O : Set E4}
    (hO : IsOpen O) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O)
    {x : E4} (hx : x ∈ O) (i : Fin 4) (v : E4) :
    fderiv ℝ (actualNativeMatrixNeck B i) x v =
      matrixRead (fderiv ℝ (B i) x v) := by
  let L := actualB2811AdjointMatrixReadCLM
  have he : actualNativeMatrixNeck B i = L ∘ B i :=
    funext fun x => (actualB2811AdjointMatrixReadCLM_apply _).symm
  have hD := ((hB i x hx).contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hd : HasFDerivAt (L ∘ B i) (L.comp (fderiv ℝ (B i) x)) x :=
    L.hasFDerivAt.comp x hD.hasFDerivAt
  calc
    fderiv ℝ (actualNativeMatrixNeck B i) x v = L (fderiv ℝ (B i) x v) := by
      rw [he]
      exact congrArg (fun T : E4 →L[ℝ] Mat => T v) hd.fderiv
    _ = _ := actualB2811AdjointMatrixReadCLM_apply _

private theorem same_actual_adj_curvature_on_physical_collar
    (B : Fin 4 → E4 → V) {O : Set E4} (hO : IsOpen O)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O)
    {x : E4} (hx : x ∈ O) (i j : Fin 4) :
    _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameCurvature (actualNativeMatrixNeck B) i j x =
      matrixRead (originalF B (fun i j x =>
        fderiv ℝ (B j) x (S4StereographicMetric.basis i)) x i j) := by
  obtain ⟨_,hSub,hAdd,hBracket,_⟩ :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  unfold _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameCurvature _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod.ambientConnExterior originalF _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow
  rw [hAdd,hSub,hBracket]
  rw [same_actual_adj_read_fderiv_on_physical_collar B hO hB hx,
    same_actual_adj_read_fderiv_on_physical_collar B hO hB hx]
  simp only [actualNativeMatrixNeck]
  exact add_sub_assoc _ _ _

-- Use the positive norm bound of the original physical continuous linear map.
-- The norm is on its vector values, not on the space of CLMs.
private theorem actual_same_native_matrix_read_has_a_positive_bound :
    ∃ Cmat : ℝ, 0 < Cmat ∧
      ∀ v : V, ‖actualB2811AdjointMatrixReadCLM v‖ ≤ Cmat * ‖v‖ := by
  exact ContinuousLinearMap.bound (actualB2811AdjointMatrixReadCLM : V →L[ℝ] Mat)

private def actualCommonNativeMatrixReadBound : ℝ :=
  Classical.choose actual_same_native_matrix_read_has_a_positive_bound

private theorem actual_common_native_matrix_read_bound_positive :
    0 < actualCommonNativeMatrixReadBound :=
  (Classical.choose_spec actual_same_native_matrix_read_has_a_positive_bound).1

private theorem actual_common_native_matrix_read_bound_le (v : V) :
    ‖actualB2811AdjointMatrixReadCLM v‖ ≤ actualCommonNativeMatrixReadBound * ‖v‖ :=
  (Classical.choose_spec actual_same_native_matrix_read_has_a_positive_bound).2 v

private theorem same_actual_adj_entries_native_square_bound
    (B : Fin 4 → E4 → V) {O : Set E4} (hO : IsOpen O)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O) {x : E4} (hx : x ∈ O) :
    _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameCurvatureSquare (actualNativeMatrixNeck B) x ≤
      8 * actualCommonNativeMatrixReadBound^2 *
        _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (originalF B (fun i j x =>
          fderiv ℝ (B j) x (S4StereographicMetric.basis i)) x) := by
  let L := actualB2811AdjointMatrixReadCLM
  let F := originalF B (fun i j x => fderiv ℝ (B j) x (S4StereographicMetric.basis i)) x
  have h (i j : Fin 4) (p q : Fin 2) :
      ‖_root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameCurvature (actualNativeMatrixNeck B) i j x p q‖ ^ 2 ≤ actualCommonNativeMatrixReadBound^2 * ‖F i j‖^2 := by
    rw [same_actual_adj_curvature_on_physical_collar B hO hB hx i j,
      ← actualB2811AdjointMatrixReadCLM_apply, ← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact (Matrix.norm_entry_le_entrywise_sup_norm (L (F i j))).trans
      (actual_common_native_matrix_read_bound_le (F i j))
  unfold _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameCurvatureSquare
  calc
    _ ≤ ∑ i : Fin 4, ∑ j : Fin 4, ∑ _p : Fin 2, ∑ _q : Fin 2, actualCommonNativeMatrixReadBound^2 * ‖F i j‖^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => h i j p q
    _ = 8 * actualCommonNativeMatrixReadBound^2 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare F := by
      have hTwo (x : ℝ) : (∑ _p : Fin 2, ∑ _q : Fin 2, x) = 4 * x := by
        simp only [Fin.sum_univ_two]
        ring
      calc
        _ = ∑ i : Fin 4, ∑ j : Fin 4,
            (4 * actualCommonNativeMatrixReadBound^2) * ‖F i j‖^2 := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact (hTwo _).trans (mul_assoc (4 : ℝ) _ _).symm
        _ = (4 * actualCommonNativeMatrixReadBound^2) *
            (∑ i : Fin 4, ∑ j : Fin 4, ‖F i j‖^2) := by
          simp only [Finset.mul_sum]
        _ = _ := by
          unfold _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare
          ring


private theorem same_actual_signed_collar_is_its_native_matrix_density
    (B : Fin 4 → E4 → V) {O : Set E4} (hO : IsOpen O)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O) :
    EqOn (sameStokesIntegrand (actualNativeMatrixNeck B))
      (actualOriginalSignedNativeNeckDensity B (fun i j x =>
        fderiv ℝ (B j) x (S4StereographicMetric.basis i))) O := by
  intro x hx
  let M := actualNativeMatrixNeck B
  have hD := (_root_.KnotHolonomy.ProofExecution20261113.OriginalFourDimensionalChernSimonsDifferential.the_original_chern_simons_differential_is_the_curvature_square O M hO
    (same_actual_adj_read_is_smooth_on_physical_collar B hB)).2 x hx
  change
    (fderiv ℝ (_root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod.ambientConnCS M 1 2 3) x (S4StereographicMetric.basis 0) -
      fderiv ℝ (_root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod.ambientConnCS M 0 2 3) x (S4StereographicMetric.basis 1) +
      fderiv ℝ (_root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod.ambientConnCS M 0 1 3) x (S4StereographicMetric.basis 2) -
      fderiv ℝ (_root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod.ambientConnCS M 0 1 2) x (S4StereographicMetric.basis 3)) =
    (2 : ℂ) * Matrix.trace (_root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameCurvature M 0 1 x * _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameCurvature M 2 3 x -
      _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameCurvature M 0 2 x * _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameCurvature M 1 3 x +
      _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameCurvature M 0 3 x * _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameCurvature M 1 2 x) at hD
  unfold sameStokesIntegrand actualOriginalSignedNativeNeckDensity
  change (fderiv ℝ (_root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod.ambientConnCS M 1 2 3) x (S4StereographicMetric.basis 0) -
      fderiv ℝ (_root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod.ambientConnCS M 0 2 3) x (S4StereographicMetric.basis 1) +
      fderiv ℝ (_root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod.ambientConnCS M 0 1 3) x (S4StereographicMetric.basis 2) -
      fderiv ℝ (_root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothNativeSphereCarriesItsActualDegreePeriod.ambientConnCS M 0 1 2) x (S4StereographicMetric.basis 3)).re /
        (8 * Real.pi ^ 2) = _
  have h₂re : (2 : ℂ).re = 2 := by norm_num
  have h₂im : (2 : ℂ).im = 0 := by norm_num
  rw [hD]
  simp only [M,same_actual_adj_curvature_on_physical_collar B hO hB hx,
    Complex.mul_re,h₂re,h₂im,zero_mul,sub_zero]


-- Exactly the actual B2740 Borel readout on the original adjoint value V.
local instance : MeasurableSpace V := borel V
local instance : BorelSpace V := ⟨rfl⟩

private theorem original_curvature_rows_and_raw_density_are_continuous_on_same_smooth_collar
    (K₀ : Set E4) (g : MetricField) (O : Set E4) (B : Fin 4 → E4 → V)
    (hg : ∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀)
    (hp : ∀ x ∈ K₀, (g x).PosDef)
    (hO : IsOpen O) (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O) :
    let P := fun i j x => fderiv ℝ (B j) x (S4StereographicMetric.basis i)
    (∀ i j, ContinuousOn (fun x => originalF B P x i j) (K₀ ∩ O)) ∧
      ContinuousOn (nativeObservedEnergyDensity g B P) (K₀ ∩ O) := by
  intro P
  let F := originalF B P
  have hGram : ContinuousOn g K₀ := continuousOn_pi.2 fun i => continuousOn_pi.2 (hg i)
  have hInv := continuous_inverse_on_actual_compact hGram hp
  have hInvRow (i j : Fin 4) : ContinuousOn (fun x => ((g x)⁻¹) i j) (K₀ ∩ O) :=
    ((continuous_id.matrix_elem i j).comp_continuousOn' hInv).mono inter_subset_left
  have hDet : ContinuousOn (fun x => Real.sqrt (g x).det) (K₀ ∩ O) :=
    (Real.continuous_sqrt.comp_continuousOn' (continuous_id.matrix_det.comp_continuousOn' hGram)).mono inter_subset_left
  have hP (i j : Fin 4) : ContinuousOn (P i j) O :=
    ((hB j).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const
  have hF (i j : Fin 4) : ContinuousOn (fun x => F x i j) (K₀ ∩ O) := by
    change ContinuousOn (fun x => P i j x - P j i x + _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket (B i x) (B j x)) (K₀ ∩ O)
    apply (((hP i j).sub (hP j i)).add
      (_root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket.continuous₂.comp_continuousOn ((hB i).continuousOn.prodMk (hB j).continuousOn))).mono
    exact inter_subset_right
  have hQ : ContinuousOn (fun x => _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (g x)⁻¹ (F x)) (K₀ ∩ O) := by
    unfold _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ =>
        continuousOn_finsetSum _ fun l _ =>
          ((hInvRow i k).mul (hInvRow j l)).mul ((hF i j).inner (hF k l)))
  exact ⟨hF,hDet.mul ((Real.continuous_sqrt.comp_continuousOn' hQ).pow 2)⟩

private theorem original_smooth_representative_keeps_same_physical_ring_measure
    (K₀ U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (hg : ∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀)
    (hp : ∀ x ∈ K₀, (g x).PosDef)
    (hUK : U ⊆ K₀) (hθ : ∀ x ∈ U, θ x = 1)
    (c : E4) (a R : ℝ) (A : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) (m : FiniteMeasure E4) (ρ : E4 → ℝ≥0∞)
    (hρ : ρ =ᵐ[(volume : Measure E4)] (fun x =>
      ENNReal.ofReal (nativeCutoffEnergyDensity K₀ θ g A J x)))
    (hμ : (m : Measure E4) = (volume : Measure E4).withDensity ρ)
    (hU : actualLogCoreRing c a R ⊆ U) (O : Set E4) (B : Fin 4 → E4 → V)
    (hRead : SameOriginalSmoothNeckRead c a R A J O B) :
    let P := fun i j x => fderiv ℝ (B j) x (S4StereographicMetric.basis i)
    let Bnd := actualLogCoreRing c a R
    let rawB := Bnd.indicator (nativeObservedEnergyDensity g B P)
    Measurable rawB ∧ (∀ x, 0 ≤ rawB x) ∧ Integrable rawB (volume : Measure E4) ∧
    (∀ Q : Set E4, MeasurableSet Q → Q ⊆ Bnd →
      (m : Measure E4) Q = ∫⁻ x in Q, ENNReal.ofReal (rawB x)) := by
  classical
  intro P Bnd rawB
  rcases hRead with ⟨hO,hBO,hB,hA,hJ⟩
  have hOpen : IsOpen Bnd := actual_core_ring_open c a R
  have hContinuity := (original_curvature_rows_and_raw_density_are_continuous_on_same_smooth_collar K₀ g O B hg hp hO hB).2
  have hKB : Bnd ⊆ K₀ := hU.trans hUK
  have hBound : Bnd ⊆ K₀ ∩ O := fun x hx => ⟨hKB hx,hBO hx⟩
  have hRawM : Measurable rawB :=
    (hContinuity.mono hBound).measurable_piecewise continuousOn_const hOpen.measurableSet
  have hRaw0 (x : E4) : 0 ≤ rawB x := by
    by_cases hx : x ∈ Bnd
    · rw [show rawB x = nativeObservedEnergyDensity g B P x from Set.indicator_of_mem hx _]
      exact native_raw_energy_nonnegative g B P x
    · simp [rawB,Set.indicator_of_notMem hx]
  have hRawAE : ρ =ᵐ[(volume : Measure E4).restrict Bnd] (fun x => ENNReal.ofReal (rawB x)) := by
    have hc := ae_mono (Measure.restrict_le_self (s := Bnd)) hρ
    have hAs := Filter.eventually_all.2 hA
    have hJs := Filter.eventually_all.2 (fun i : Fin 4 => Filter.eventually_all.2 (hJ i))
    filter_upwards [ae_restrict_mem hOpen.measurableSet,hc,hAs,hJs] with x hx hρx hAx hJx
    rw [hρx]
    congr 1
    have hKx := hKB hx
    rw [show nativeCutoffEnergyDensity K₀ θ g A J x =
        nativeObservedEnergyDensity g A J x by
      simp [nativeCutoffEnergyDensity,Set.indicator_of_mem hKx,hθ x (hU hx)]]
    rw [show rawB x = nativeObservedEnergyDensity g B P x from Set.indicator_of_mem hx _]
    unfold nativeObservedEnergyDensity
    change Real.sqrt (g x).det * (Real.sqrt (_root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (g x)⁻¹ (originalF A J x)))^2 =
      Real.sqrt (g x).det * (Real.sqrt (_root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (g x)⁻¹ (originalF B P x)))^2
    rw [show originalF A J x = originalF B P x by
      funext i j
      change J i j x - J j i x + _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket (A i x) (A j x) =
        P i j x - P j i x + _root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.bracket (B i x) (B j x)
      rw [hAx i,hAx j,hJx i j,hJx j i]]
  have hReadQ (Q : Set E4) (hQ : MeasurableSet Q) (hSub : Q ⊆ Bnd) :
      (m : Measure E4) Q = ∫⁻ x in Q, ENNReal.ofReal (rawB x) := by
    rw [hμ,withDensity_apply _ hQ]
    exact lintegral_congr_ae
      (ae_mono (Measure.restrict_mono_set volume hSub) hRawAE)
  refine ⟨hRawM,hRaw0,⟨hRawM.aestronglyMeasurable, ?_⟩,hReadQ⟩
  apply (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hRaw0)).2
  have hFull : (∫⁻ x, ENNReal.ofReal (rawB x)) = ∫⁻ x in Bnd, ENNReal.ofReal (rawB x) := by
    rw [← lintegral_indicator hOpen.measurableSet]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ Bnd <;> simp [rawB,hx]
  rw [hFull,← hReadQ Bnd hOpen.measurableSet subset_rfl]
  exact measure_lt_top _ _

open private adjacent_actual_period_bound physical_sphere_norm from
  KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalLogAnnulusHasItsActualSignedChernSimonsStokes
open private trace_scale projected_coordinate_bound evaluateCurvature sphereProjection from
  KnotHolonomy.ProofExecution20261113.OriginalNativeRadialCurvatureSuppliesItsActualTangentTrace
open private period_constant_and_endpoint_gap from
  KnotHolonomy.ProofExecution20261113.OriginalSeparatedWindowsBoundTheirActualPeriodicAnnulusEnergy

private theorem actual_middle_log_annulus_open (c : E4) (l u : ℝ) :
    IsOpen (sameLogAnnulus c l u) := by
  change IsOpen ((fun x : E4 => ‖x-c‖) ⁻¹' Ioo (Real.exp l) (Real.exp u))
  exact isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm

private theorem actual_log_cutoff_set_inside_physical_ring
    (c : E4) (a R l u : ℝ) (hl : a ≤ l) (hu : Real.exp u ≤ R) :
    sameLogAnnulus c l u ⊆ actualLogCoreRing c a R := by
  intro x hx
  rw [sameLogAnnulus,Set.mem_ofPred_eq,← dist_eq_norm] at hx
  exact ⟨(Real.exp_le_exp.mpr hl).trans_lt hx.1,hx.2.trans_le hu⟩

private theorem actual_Neck_indicators_keep_and_zero_same_curvature
    (B : Fin 4 → E4 → V) (P : Fin 4 → Fin 4 → E4 → V) (Bnd : Set E4) :
    let A₀ : Fin 4 → E4 → V := fun i => Bnd.indicator (B i)
    let J₀ : Fin 4 → Fin 4 → E4 → V := fun i j => Bnd.indicator (P i j)
    (∀ x ∈ Bnd, originalF A₀ J₀ x = originalF B P x) ∧
    (∀ x ∉ Bnd, originalF A₀ J₀ x = 0) := by
  classical
  intro A₀ J₀
  have hFyes {x : E4} (hx : x ∈ Bnd) : originalF A₀ J₀ x = originalF B P x := by
    funext i j
    simp [originalF,_root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow,A₀,J₀,Set.indicator_of_mem hx]
  have hFno {x : E4} (hx : x ∉ Bnd) : originalF A₀ J₀ x = 0 := by
    funext i j
    simp [originalF,_root_.KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.curvatureRow,A₀,J₀,Set.indicator_of_notMem hx]
  exact ⟨fun _ hx => hFyes hx,fun _ hx => hFno hx⟩

private theorem actual_original_truncated_collar_read_is_borel
    (B : Fin 4 → E4 → V) (O Bnd : Set E4)
    (hO : IsOpen O) (hOpen : IsOpen Bnd) (hBO : Bnd ⊆ O)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O) :
    let P := fun i j x => fderiv ℝ (B j) x (S4StereographicMetric.basis i)
    let A₀ : Fin 4 → E4 → V := fun i => Bnd.indicator (B i)
    let J₀ : Fin 4 → Fin 4 → E4 → V := fun i j => Bnd.indicator (P i j)
    (∀ i j, Measurable (fun x => originalF A₀ J₀ x i j)) ∧
      Measurable (fun x => ENNReal.ofReal (nativeObservedEnergyDensity (fun _ => 1) A₀ J₀ x)) := by
  classical
  intro P A₀ J₀
  obtain ⟨hYes,hNo⟩ := actual_Neck_indicators_keep_and_zero_same_curvature B P Bnd
  have hFyes {x : E4} (hx : x ∈ Bnd) : originalF A₀ J₀ x = originalF B P x := hYes x hx
  have hFno {x : E4} (hx : x ∉ Bnd) : originalF A₀ J₀ x = 0 := hNo x hx
  -- Use the identical already-kernel-checked continuity rows in the original
  -- small Gram/readout proof, not a second application of the bracket elaborator.
  have hrI (i j : Fin 4) : ContinuousOn (fun _ : E4 => (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) Bnd :=
    continuousOn_const
  have hClose : Bnd ⊆ Bnd ∩ O := fun x hx => ⟨hx,hBO hx⟩
  have hRowsAndRaw := original_curvature_rows_and_raw_density_are_continuous_on_same_smooth_collar
    Bnd (fun _ => 1) O B hrI (fun _ _ => Matrix.PosDef.one) hO hB
  have hFC (i j : Fin 4) : ContinuousOn (fun x => originalF B P x i j) Bnd :=
    (hRowsAndRaw.1 i j).mono hClose
  have hF (i j : Fin 4) : Measurable (fun x => originalF A₀ J₀ x i j) := by
    have hind : (fun x => originalF A₀ J₀ x i j) =
        Bnd.indicator (fun x => originalF B P x i j) := by
      funext x
      by_cases hx : x ∈ Bnd
      · rw [hFyes hx,Set.indicator_of_mem hx]
      · rw [hFno hx,Set.indicator_of_notMem hx]; rfl
    rw [hind]
    exact (hFC i j).measurable_piecewise continuousOn_const hOpen.measurableSet
  -- The identity Gram is auxiliary for B2740 frame/trace, not the neck measure.
  have hIC : ContinuousOn (nativeObservedEnergyDensity (fun _ => 1) B P) Bnd :=
    hRowsAndRaw.2.mono hClose
  have hIR : (nativeObservedEnergyDensity (fun _ => 1) A₀ J₀) =
      Bnd.indicator (nativeObservedEnergyDensity (fun _ => 1) B P) := by
    funext x
    by_cases hx : x ∈ Bnd
    · rw [Set.indicator_of_mem hx]
      change Real.sqrt (1 : Matrix (Fin 4) (Fin 4) ℝ).det *
          (Real.sqrt (_root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ (originalF A₀ J₀ x)))^2 =
        Real.sqrt (1 : Matrix (Fin 4) (Fin 4) ℝ).det *
          (Real.sqrt (_root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ (originalF B P x)))^2
      rw [hFyes hx]
    · rw [Set.indicator_of_notMem hx]
      change Real.sqrt (1 : Matrix (Fin 4) (Fin 4) ℝ).det *
          (Real.sqrt (_root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ (originalF A₀ J₀ x)))^2 = 0
      rw [hFno hx]
      let m := Module.finrank ℝ V
      let b : OrthonormalBasis (Fin m) ℝ V := stdOrthonormalBasis ℝ V
      have hb (k : Fin m) : b.repr (0 : V) k = 0 := by
        rw [map_zero]; rfl
      have h0 : _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare
          (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ (0 : Fin 4 → Fin 4 → V) = 0 := by
        unfold _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.metricTwoSquare
        simp only [Pi.zero_apply,originalRealColorInner_eq b,hb,mul_zero,Finset.sum_const_zero]
      rw [h0,Real.sqrt_zero,show (0 : ℝ)^2 = 0 by norm_num,mul_zero]
  have hIRm : Measurable (nativeObservedEnergyDensity (fun _ => 1) A₀ J₀) := by
    rw [hIR]
    exact hIC.measurable_piecewise continuousOn_const hOpen.measurableSet
  exact ⟨hF, ENNReal.continuous_ofReal.measurable.comp hIRm⟩

private theorem original_B2740_physical_frame_borel_and_projected_bound
    (c : E4) (B : Fin 4 → E4 → V) (P : Fin 4 → Fin 4 → E4 → V)
    (hF : ∀ i j, Measurable (fun x => originalF B P x i j))
    (hI : Measurable (fun x => ENNReal.ofReal (nativeObservedEnergyDensity (fun _ => 1) B P x))) :
    (∀ p : S3, frame4 p 0 = (p : E4) ∧
      (∀ i j : Fin 4, ⟪frame4 p i, frame4 p j⟫_ℝ = if i = j then 1 else 0) ∧
      (Matrix.of (fun i j : Fin 4 => (frame4 p j) i) : Matrix (Fin 4) (Fin 4) ℝ).det = 1) ∧
    (∀ i j, Measurable (fun z : ℝ × S3 => _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.row3 c B P z.1 z.2 i j)) ∧
    (∀ r p, trace3 c B P r p ≤ 9 * _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.projected4 c B P r p) := by
  let gOne : MetricField := fun _ => 1
  have hSm (i j : Fin 4) : ContDiff ℝ ∞ (fun x : E4 => gOne x i j) := contDiff_const
  have hPo (x : E4) (_ : x ∈ Metric.closedBall c 1) : (gOne x).PosDef := Matrix.PosDef.one
  have hAt : gOne c = 1 := rfl
  have h := @_root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.the_same_good_native_spheres_supply_their_actual_three_dimensional_curvature
    c gOne B P hSm hPo hAt hF hI
  exact ⟨h.1,h.2.1,fun r p => (h.2.2.1 r p).2⟩

private theorem same_finite_norm_square_rows_are_Borel
    {X T : Type*} [MeasurableSpace X] [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T]
    (R : Fin 3 → Fin 3 → X → T) (h : ∀ i j, Measurable (R i j)) :
    Measurable (fun x : X => ENNReal.ofReal ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ‖R i j x‖^2)) := by
  have hsq (i j : Fin 3) : Measurable (fun x : X => ‖R i j x‖^2) := (h i j).norm.pow_const 2
  have hrow (i : Fin 3) : Measurable (fun x : X => ∑ j : Fin 3, ‖R i j x‖^2) :=
    Finset.measurable_sum Finset.univ (fun j _ => hsq i j)
  have halls : Measurable (fun x : X => ∑ i : Fin 3, ∑ j : Fin 3, ‖R i j x‖^2) :=
    Finset.measurable_sum Finset.univ (fun i _ => hrow i)
  have hhalf : Measurable (fun _ : X => (1 / 2 : ℝ)) := measurable_const
  exact ENNReal.measurable_ofReal.comp (hhalf.mul halls)

-- The original B2740 allowed 4M for its full actual source. Bound this one
-- typed composition alone to 1.6M; all other helpers keep their 650k limit.
set_option maxHeartbeats 1600000 in
private theorem original_actual_log_trace_is_measurable
    (c : E4) (B : Fin 4 → E4 → V) (P : Fin 4 → Fin 4 → E4 → V)
    (hRows : ∀ i j, Measurable (fun z : ℝ × S3 => _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.row3 c B P z.1 z.2 i j)) :
    Measurable (fun z : ℝ × S3 => ENNReal.ofReal (trace3 c B P (Real.exp z.1) z.2)) := by
  let R (i j : Fin 3) (z : ℝ × S3) : V := _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.row3 c B P z.1 z.2 i j
  let ψ : (ℝ × S3) → ℝ≥0∞ := fun z => ENNReal.ofReal (trace3 c B P z.1 z.2)
  let φ : (ℝ × S3) → (ℝ × S3) := fun z => (Real.exp z.1,z.2)
  have hBorel : Measurable ψ := by
    change Measurable (fun z : ℝ × S3 =>
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3, ‖R i j z‖^2))
    exact same_finite_norm_square_rows_are_Borel R hRows
  have hExp : Measurable φ :=
    (Real.continuous_exp.measurable.comp measurable_fst).prodMk measurable_snd
  have hCompose : Measurable (ψ ∘ φ) := hBorel.comp hExp
  change Measurable (ψ ∘ φ)
  exact hCompose

private theorem original_actual_tangent_projected_bound_in_coordinates
    (c : E4) (B : Fin 4 → E4 → V) (P : Fin 4 → Fin 4 → E4 → V) (r : ℝ) (p : S3)
    (h : trace3 c B P r p ≤ 9 * _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.projected4 c B P r p) :
    trace3 c B P r p ≤ 9 * (r^4 * (16 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (originalF B P (c + r • (p : E4))))) := by
  let F := originalF B P (c + r • (p : E4))
  have hs := trace_scale F r p
  have hp := projected_coordinate_bound F p
  have hPow : 0 ≤ r^4 := by positivity
  have hr : _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.projected4 c B P r p ≤ r^4 * (16 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare F) := by
    unfold _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.projected4
    rw [hs]
    exact mul_le_mul_of_nonneg_left hp hPow
  exact h.trans (mul_le_mul_of_nonneg_left hr (by norm_num))

private theorem original_actual_trace_ofReal_weight_exact (a w f : ℝ≥0∞) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : a = ENNReal.ofReal u)
    (hw : w = ENNReal.ofReal v) (z : ℝ) (hf : f = ENNReal.ofReal z) :
    a * w * f = ENNReal.ofReal (u * v * z) := by
  calc
    a * w * f = (ENNReal.ofReal u * ENNReal.ofReal v) * ENNReal.ofReal z := by rw [h,hw,hf]
    _ = ENNReal.ofReal (u * v) * ENNReal.ofReal z :=
      congrArg (fun n : ℝ≥0∞ => n * ENNReal.ofReal z) (ENNReal.ofReal_mul hu).symm
    _ = ENNReal.ofReal (u * v * z) := (ENNReal.ofReal_mul (mul_nonneg hu hv)).symm

private theorem actual_native_projected_trace_frame_and_density_comparison
    (c : E4) (a R : ℝ) (g : MetricField) (O : Set E4) (B : Fin 4 → E4 → V)
    (Cg : ℝ) (hCg : 0 ≤ Cg)
    (hO : IsOpen O) (hBO : actualLogCoreRing c a R ⊆ O)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O) :
    let Bnd := actualLogCoreRing c a R
    let P := fun i j x => fderiv ℝ (B j) x (S4StereographicMetric.basis i)
    let rawB := Bnd.indicator (nativeObservedEnergyDensity g B P)
    let A₀ : Fin 4 → E4 → V := fun i => Bnd.indicator (B i)
    let J₀ : Fin 4 → Fin 4 → E4 → V := fun i j => Bnd.indicator (P i j)
    let tr : ℝ × S3 → ℝ≥0∞ := fun z =>
      ENNReal.ofReal (trace3 c A₀ J₀ (Real.exp z.1) z.2)
    let C : ℝ≥0 := ⟨576 * Cg,mul_nonneg (by norm_num) hCg⟩
    (∀ x ∈ Bnd, _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (originalF B P x) ≤
      4 * Cg * nativeObservedEnergyDensity g B P x) →
    (∀ p : S3, frame4 p 0 = (p : E4) ∧
      (∀ i j : Fin 4, ⟪frame4 p i, frame4 p j⟫_ℝ = if i = j then 1 else 0) ∧
      (Matrix.of (fun i j : Fin 4 => (frame4 p j) i) : Matrix (Fin 4) (Fin 4) ℝ).det = 1) ∧
    Measurable tr ∧ (∀ s p,
      tr (s,p) ≤ (C : ℝ≥0∞) * ENNReal.ofReal ((Real.exp s)^4) *
        ENNReal.ofReal (rawB (c + Real.exp s • (p : E4)))) := by
  classical
  intro Bnd P rawB A₀ J₀ tr C hCmp
  have hOpen : IsOpen Bnd := actual_core_ring_open c a R
  obtain ⟨hYes,hNo⟩ := actual_Neck_indicators_keep_and_zero_same_curvature B P Bnd
  obtain ⟨hF,hIRm⟩ := actual_original_truncated_collar_read_is_borel B O Bnd hO hOpen hBO hB
  have hParent := original_B2740_physical_frame_borel_and_projected_bound c A₀ J₀ hF hIRm
  have hTr : Measurable tr := original_actual_log_trace_is_measurable c A₀ J₀ hParent.2.1
  have h0 : _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (0 : Fin 4 → Fin 4 → V) = 0 := by
    unfold _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare
    simp only [Pi.zero_apply,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),Finset.sum_const_zero,mul_zero]
  have hShape (s : ℝ) (p : S3) :
      trace3 c A₀ J₀ (Real.exp s) p ≤
        (576 * Cg) * (Real.exp s)^4 * rawB (c + Real.exp s • (p : E4)) := by
    let r := Real.exp s
    let x := c + r • (p : E4)
    have hBound := original_actual_tangent_projected_bound_in_coordinates c A₀ J₀ r p (hParent.2.2 r p)
    change trace3 c A₀ J₀ r p ≤ 9 * (r^4 * (16 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (originalF A₀ J₀ x))) at hBound
    by_cases hx : x ∈ Bnd
    · have hr : rawB x = nativeObservedEnergyDensity g B P x :=
        Set.indicator_of_mem hx _
      have hb : _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (originalF A₀ J₀ x) ≤ 4 * Cg * rawB x := by
        rw [hYes x hx,hr]
        exact hCmp x hx
      have hPow : 0 ≤ r^4 := pow_nonneg (Real.exp_pos s).le 4
      calc
        _ ≤ 9 * (r^4 * (16 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (originalF A₀ J₀ x))) := hBound
        _ ≤ 9 * (r^4 * (16 * (4 * Cg * rawB x))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 16)) hPow) (by norm_num : (0:ℝ) ≤ 9)
        _ = _ := by ring
    · have hr : rawB x = 0 := Set.indicator_of_notMem hx _
      rw [hNo x hx,h0,mul_zero,mul_zero,mul_zero] at hBound
      change trace3 c A₀ J₀ r p ≤ (576 * Cg) * r^4 * rawB x
      rw [hr,mul_zero]
      exact hBound
  have hn : 0 ≤ 576 * Cg := mul_nonneg (by norm_num) hCg
  have hCoe : (C : ℝ≥0∞) = ENNReal.ofReal (576 * Cg) :=
    (@ENNReal.ofReal_coe_nnreal C).symm
  have hPoint (s : ℝ) (p : S3) :
      tr (s,p) ≤ (C : ℝ≥0∞) * ENNReal.ofReal ((Real.exp s)^4) *
        ENNReal.ofReal (rawB (c + Real.exp s • (p : E4))) :=
    (ENNReal.ofReal_le_ofReal (hShape s p)).trans_eq
      (original_actual_trace_ofReal_weight_exact (C : ℝ≥0∞)
        (ENNReal.ofReal ((Real.exp s)^4)) (ENNReal.ofReal (rawB (c + Real.exp s • (p : E4))))
        (576 * Cg) ((Real.exp s)^4) hn (pow_nonneg (Real.exp_pos s).le 4) hCoe rfl
        (rawB (c + Real.exp s • (p : E4))) rfl).symm
  exact ⟨hParent.1,hTr,hPoint⟩

private theorem actual_full_native_curve_has_its_same_good_physical_traces
    (c : E4) (a R : ℝ) (L : ℕ) (g : MetricField) (m : FiniteMeasure E4)
    (O : Set E4) (B : Fin 4 → E4 → V)
    (Cg : ℝ) (hCg : 0 ≤ Cg)
    (hO : IsOpen O) (hBO : actualLogCoreRing c a R ⊆ O)
    (hB : ∀ i, ContDiffOn ℝ ∞ (B i) O)
    (hComplete : Real.exp (a + ((L+1 : ℕ) : ℝ)) < R)
    (hK : R ≤ Real.exp (a + ((L+2 : ℕ) : ℝ))) :
    let Bnd := actualLogCoreRing c a R
    let P := fun i j x => fderiv ℝ (B j) x (S4StereographicMetric.basis i)
    let rawB := Bnd.indicator (nativeObservedEnergyDensity g B P)
    let M := ⨆ i : Fin (L+2), (m : Measure E4) (actualClippedUnitLogShell c a R i.val)
    M ≠ ⊤ → Measurable rawB →
    (∀ Q : Set E4, MeasurableSet Q → Q ⊆ Bnd →
      (m : Measure E4) Q = ∫⁻ x in Q, ENNReal.ofReal (rawB x)) →
    (∀ x ∈ Bnd, _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (originalF B P x) ≤
      4 * Cg * nativeObservedEnergyDensity g B P x) →
    (∀ p : S3, frame4 p 0 = (p : E4) ∧
      (∀ i j : Fin 4, ⟪frame4 p i, frame4 p j⟫_ℝ = if i = j then 1 else 0) ∧
      (Matrix.of (fun i j : Fin 4 => (frame4 p j) i) : Matrix (Fin 4) (Fin 4) ℝ).det = 1) ∧
    ∃ t : Fin (L+1) → ℝ,
      (∀ i, t i ∈ Ioo (a + (i.val : ℝ)) (a + (i.val : ℝ)+1)) ∧ StrictMono t ∧
      (∀ i, 0 < Real.exp (t i) ∧ Real.exp (t i) < R ∧
        (∀ p : S3, c + Real.exp (t i) • (p : E4) ∈ Bnd) ∧
        (∫⁻ p, ENNReal.ofReal (trace3 c B P (Real.exp (t i)) p) ∂sphereSurfaceMeasure) ≤
          ENNReal.ofReal (576 * (Cg * M.toReal))) ∧
      (∀ i j, j.val = i.val + 1 →
        1 < Real.exp (t j) / Real.exp (t i) ∧ Real.exp (t j) / Real.exp (t i) < Real.exp 2) := by
  classical
  intro Bnd P rawB M hM hRawMeas hRead hCmp
  let A₀ : Fin 4 → E4 → V := fun i => Bnd.indicator (B i)
  let J₀ : Fin 4 → Fin 4 → E4 → V := fun i j => Bnd.indicator (P i j)
  let tr : ℝ × S3 → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (trace3 c A₀ J₀ (Real.exp z.1) z.2)
  let C : ℝ≥0 := ⟨576 * Cg,mul_nonneg (by norm_num) hCg⟩
  obtain ⟨hFrame,hTr,hPoint⟩ :=
    actual_native_projected_trace_frame_and_density_comparison c a R g O B Cg hCg hO hBO hB hCmp
  obtain ⟨hYes,_⟩ := actual_Neck_indicators_keep_and_zero_same_curvature B P Bnd
  have hFyes {x : E4} (hx : x ∈ Bnd) : originalF A₀ J₀ x = originalF B P x := hYes x hx
  have hmass (i : ℕ) :
      ((volume : Measure E4).withDensity (fun x => ENNReal.ofReal (rawB x)))
          (actualClippedUnitLogShell c a R i) ≤ M := by
    rw [withDensity_apply _ (actual_shell_measurable c a R i),
      ← hRead _ (actual_shell_measurable c a R i) (actual_shell_inside_ring c a R i)]
    exact same_actual_clip_shell_bounded_by_grid_max c a R m (L+2) hK i
  have hUpper (i : Fin (L+1)) : Real.exp (a+(i.val : ℝ)+1) ≤
      Real.exp (a+((L+1 : ℕ) : ℝ)) := by
    rw [exp_nat_succ]
    have hn : ((i.val+1 : ℕ) : ℝ) ≤ ((L+1 : ℕ) : ℝ) := by
      exact_mod_cast i.isLt
    exact Real.exp_le_exp.mpr (add_le_add (le_refl a) hn)
  have hEnds (i : Fin ((L+2)-1)) :
      Real.exp (a + (i.val : ℝ)+1) < R := by
    have hi : i.val < L+1 := by omega
    exact (hUpper ⟨i.val,hi⟩).trans_lt hComplete
  have hSel := _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalResidualHasItsActualLogShellAlternative.ShellSupport.the_same_complete_unit_log_shells_supply_their_actual_good_native_traces
    c a R (L+2) (fun x => ENNReal.ofReal (rawB x)) M C tr hEnds hmass hM
    (ENNReal.continuous_ofReal.measurable.comp hRawMeas) hTr hPoint
  have hSel' :
      ∃ t : Fin (L+1) → ℝ,
        (∀ i, t i ∈ Ioo (a + (i.val : ℝ)) (a + (i.val : ℝ)+1)) ∧ StrictMono t ∧
        (∀ i, (∫⁻ p, tr (t i,p) ∂sphereSurfaceMeasure) ≤ (C : ℝ≥0∞) * M) ∧
        (∀ i j, j.val = i.val + 1 →
          1 < Real.exp (t j) / Real.exp (t i) ∧ Real.exp (t j) / Real.exp (t i) < Real.exp 2) := by
    obtain ⟨u,hu,hmono,htrace,hratio⟩ := hSel.2.2
    -- Retain the exact selected real cuts. This map changes only the
    -- propositional bound on a Fin value, not its cell number.
    let shiftIndex (i : Fin (L+1)) : Fin ((L+2)-1) :=
      ⟨i.val,by have h := i.isLt; omega⟩
    have hIndex : StrictMono shiftIndex := by
      intro i j hij
      change i.val < j.val at hij ⊢
      exact hij
    exact ⟨u ∘ shiftIndex,fun i => hu (shiftIndex i),hmono.comp hIndex,
      fun i => htrace (shiftIndex i),fun i j h => hratio (shiftIndex i) (shiftIndex j) h⟩
  obtain ⟨t,ht,hm,hTrace,hRatio⟩ := hSel'
  have he : (C : ℝ≥0∞) * M = ENNReal.ofReal (576 * (Cg * M.toReal)) := by
    have hC : (C : ℝ≥0∞) = ENNReal.ofReal (576 * Cg) :=
      (@ENNReal.ofReal_coe_nnreal C).symm
    have hM' : M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM).symm
    have hC0 : 0 ≤ 576 * Cg := mul_nonneg (by norm_num) hCg
    calc
      (C : ℝ≥0∞) * M = ENNReal.ofReal (576 * Cg) * ENNReal.ofReal M.toReal :=
        congrArg₂ (fun u w : ℝ≥0∞ => u * w) hC hM'
      _ = ENNReal.ofReal ((576 * Cg) * M.toReal) := (ENNReal.ofReal_mul hC0).symm
      _ = ENNReal.ofReal (576 * (Cg * M.toReal)) := congrArg ENNReal.ofReal (by ring)
  have hGood (i : Fin (L+1)) :
      0 < Real.exp (t i) ∧ Real.exp (t i) < R ∧
      (∀ p : S3, c + Real.exp (t i) • (p : E4) ∈ Bnd) ∧
      (∫⁻ p, ENNReal.ofReal (trace3 c B P (Real.exp (t i)) p) ∂sphereSurfaceMeasure) ≤
        ENNReal.ofReal (576 * (Cg * M.toReal)) := by
    have hlo : a < t i :=
      (le_add_of_nonneg_right (Nat.cast_nonneg i.val)).trans_lt (ht i).1
    have hr : Real.exp (t i) < R :=
      (Real.exp_lt_exp.mpr (ht i).2).trans_le (hUpper i) |>.trans hComplete
    have hSphere (p : S3) : c + Real.exp (t i) • (p : E4) ∈ Bnd := by
      change Real.exp a < dist (c + Real.exp (t i) • (p : E4)) c ∧
        dist (c + Real.exp (t i) • (p : E4)) c < R
      rw [dist_eq_norm,physical_sphere_norm c (Real.exp_pos _) p]
      exact ⟨Real.exp_lt_exp.mpr hlo,hr⟩
    have hsame (p : S3) : ENNReal.ofReal (trace3 c B P (Real.exp (t i)) p) = tr (t i,p) := by
      unfold tr trace3 _root_.KnotHolonomy.ProofExecution20261113.OriginalGoodNativeSpheresSupplyTheirActualThreeDimensionalCurvature.row3
      rw [hFyes (hSphere p)]
    have hEq : (∫⁻ p, ENNReal.ofReal (trace3 c B P (Real.exp (t i)) p) ∂sphereSurfaceMeasure) =
        ∫⁻ p, tr (t i,p) ∂sphereSurfaceMeasure := lintegral_congr hsame
    have hIntegral : (∫⁻ p, ENNReal.ofReal (trace3 c B P (Real.exp (t i)) p) ∂sphereSurfaceMeasure) ≤
        ENNReal.ofReal (576 * (Cg * M.toReal)) := hEq.trans_le ((hTrace i).trans_eq he)
    exact ⟨Real.exp_pos _,hr,hSphere,hIntegral⟩
  exact And.intro hFrame (Exists.intro t (And.intro ht (And.intro hm (And.intro hGood hRatio))))

private def SameB2827PhysicalGaugeProvider (ε C : ℝ) : Prop :=
  ∀ (c : E4) (r : ℝ) (O : Set E4) (B : Fin 4 → E4 → V)
    (P : Fin 4 → Fin 4 → E4 → V) (δ : ℝ),
    0 < r → IsOpen O → (∀ p : S3, c+r • (p : E4) ∈ O) →
    (∀ i, ContDiffOn ℝ ∞ (B i) O) →
    (∀ p : S3, ∀ i j, P i j (c+r • (p : E4)) =
      fderiv ℝ (B j) (c+r • (p : E4)) (S4StereographicMetric.basis i)) →
    0 ≤ δ → 576 * δ ≤ ε^2 →
    actualRoundCurvatureMass (actualNativePulledOneForm c r B) ≤ ENNReal.ofReal (576 * δ) →
    ∃ k : ℤ, SameGoodSphereHasItsWeakActualPeriod c r B k δ C ∧
      |ambientConnNativeRead c r (actualNativeMatrixNeck B) - (k : ℝ)| ≤ C * (576 * δ)

private theorem actual_B2827_has_the_same_weak_gauge_on_each_chosen_physical_sphere :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ SameB2827PhysicalGaugeProvider ε C := by
  obtain ⟨ε,C,hε,hC,hG⟩ := _root_.KnotHolonomy.ProofExecution20261113.OriginalFixedRoundSphereSmallCurvatureHasItsTrueGlobalGaugeAndSignedChernSimons.the_same_actual_small_curvature_sphere_has_its_global_weak_h2_gauge_and_signed_cs
  refine ⟨ε,C,hε,hC,?_⟩
  intro c r O B P δ hr hO hp hB hP hδ hδε hE
  have hEε := hE.trans (ENNReal.ofReal_le_ofReal hδε)
  obtain ⟨h,D,Q,f,k,hcont,hSU,hD,hQ,hD0,hQ0,hf,hk,hPLp,hFLp,hInt,_,_,_,hSigned,hNear⟩ :=
    hG c r O B P hr hO hp hB hP hEε
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 576 * δ)] at he
  have hNear' : |ambientConnNativeRead c r (actualNativeMatrixNeck B) - (k : ℝ)| ≤ C * (576 * δ) :=
    hNear.trans (mul_le_mul_of_nonneg_left he hC.le)
  exact ⟨k,⟨h,D,Q,f,hcont,hSU,hD,hQ,hD0,hQ0,hf,hk,hPLp,hFLp,hInt,hSigned,hNear'⟩,hNear'⟩

private theorem actual_same_finite_log_stage_locks_its_original_weak_degrees
    (K₀ U : Set E4) (θ : E4 → ℝ) (g : MetricField)
    (hg : ∀ i j : Fin 4, ContinuousOn (fun x => g x i j) K₀)
    (hp : ∀ x ∈ K₀, (g x).PosDef) (hUK : U ⊆ K₀) (hθ : ∀ x ∈ U, θ x = 1)
    (c : E4) (a R : ℝ) (L : ℕ) (hL : 0 < L) (m : FiniteMeasure E4)
    (ρ : E4 → ℝ≥0∞) (A : Fin 4 → E4 → V) (J : Fin 4 → Fin 4 → E4 → V)
    (hρ : ρ =ᵐ[(volume : Measure E4)] (fun x =>
      ENNReal.ofReal (nativeCutoffEnergyDensity K₀ θ g A J x)))
    (hμ : (m : Measure E4) = (volume : Measure E4).withDensity ρ)
    (hU : actualLogCoreRing c a R ⊆ U)
    (hComplete : Real.exp (a+((L+1 : ℕ) : ℝ)) < R)
    (hClipped : R ≤ Real.exp (a+((L+2 : ℕ) : ℝ)))
    (O : Set E4) (B : Fin 4 → E4 → V)
    (hRep : SameOriginalSmoothNeckRead c a R A J O B)
    (ε C Cg : ℝ) (_hC : 0 < C) (hCg : 1 ≤ Cg)
    (hMetric : ∀ x ∈ K₀, ∀ A₀ J₀,
      _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (originalF A₀ J₀ x) ≤ 4 * Cg * nativeObservedEnergyDensity g A₀ J₀ x)
    (hGauge : SameB2827PhysicalGaugeProvider ε C) :
    let η := ⨆ i : Fin (L+2), (m : Measure E4) (actualClippedUnitLogShell c a R i.val)
    let Cj := 1 + 32 * actualCommonNativeMatrixReadBound^2 * Cg
    η ≠ ⊤ → 576 * (Cg * η.toReal) ≤ ε^2 →
    (2 * (576 * C * Cg) + (Cj / (8 * Real.pi ^ 2)) * 2) * η.toReal < 1 →
    SameActualSelectedNeckPeriodStage c a R m L η B Cg C Cj := by
  classical
  intro η Cj hη hTiny hLock
  let Bnd := actualLogCoreRing c a R
  let P := fun i j x => fderiv ℝ (B j) x (S4StereographicMetric.basis i)
  let rawB := Bnd.indicator (nativeObservedEnergyDensity g B P)
  let δ := Cg * η.toReal
  let M := actualNativeMatrixNeck B
  have hCg0 : 0 ≤ Cg := zero_le_one.trans hCg
  have hδ : 0 ≤ δ := mul_nonneg hCg0 ENNReal.toReal_nonneg
  have hCj : 0 < Cj := by dsimp [Cj]; positivity
  obtain ⟨hRawM,hRaw0,hRawInt,hRead⟩ :=
    original_smooth_representative_keeps_same_physical_ring_measure K₀ U θ g hg hp hUK hθ
      c a R A J m ρ hρ hμ hU O B hRep
  rcases hRep with ⟨hO,hBO,hB,hSameA,hSameJ⟩
  have hGcmp (x : E4) (hx : x ∈ Bnd) :
      _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (originalF B P x) ≤ 4 * Cg * nativeObservedEnergyDensity g B P x :=
    hMetric x (hUK (hU hx)) B P
  obtain ⟨hFrame,t,ht,hMono,hSel,hRatio⟩ :=
    actual_full_native_curve_has_its_same_good_physical_traces
      c a R L g m O B Cg hCg0 hO hBO hB hComplete hClipped hη hRawM hRead hGcmp
  obtain ⟨_,_,_,_,h2757⟩ :=
    _root_.KnotHolonomy.ProofExecution20261113.OriginalPhysicalSpherePullbackHasItsActualNonabelianCurvature.the_same_physical_sphere_pullback_has_its_actual_nonabelian_curvature_and_energy_rhs
  have hEnergy (i : Fin (L+1)) :
      (∫⁻ p, ENNReal.ofReal (trace3 c B P (Real.exp (t i)) p) ∂sphereSurfaceMeasure) =
        actualRoundCurvatureMass (actualNativePulledOneForm c (Real.exp (t i)) B) := by
    have hi := h2757 c (Real.exp (t i)) O B P (hSel i).1 hO
      (fun p => hBO ((hSel i).2.2.1 p)) hB (fun _ _ _ => rfl)
    simp only [actualRoundCurvatureMass,hi.2.2.1]
  have hE (i : Fin (L+1)) :
      actualRoundCurvatureMass (actualNativePulledOneForm c (Real.exp (t i)) B) ≤
        ENNReal.ofReal (576 * δ) := (hEnergy i).symm.le.trans (hSel i).2.2.2
  have hIntGauge (i : Fin (L+1)) :
      ∃ k : ℤ, SameGoodSphereHasItsWeakActualPeriod c (Real.exp (t i)) B k δ C ∧
        |sameLogRead c M (t i) - (k : ℝ)| ≤ (576 * C * Cg) * η.toReal := by
    obtain ⟨k,hk,hNear⟩ := hGauge c (Real.exp (t i)) O B P δ (hSel i).1 hO
      (fun p => hBO ((hSel i).2.2.1 p)) hB (fun _ _ _ => rfl) hδ hTiny (hE i)
    refine ⟨k,hk,?_⟩
    exact (show |sameLogRead c M (t i) - (k : ℝ)| ≤ C * (576 * δ) from hNear).trans_eq (by dsimp [δ]; ring)
  choose k hGaugeAt hNear using hIntGauge
  have hMain : sameLogAnnulus c a (a + ((L+1 : ℕ) : ℝ)) ⊆ Bnd :=
    actual_log_cutoff_set_inside_physical_ring c a R a _ le_rfl hComplete.le
  have hM (i : Fin 4) : ContDiffOn ℝ ∞ (M i) O :=
    same_actual_adj_read_is_smooth_on_physical_collar B hB i
  have hMCurv (x : E4) (hx : x ∈ sameLogAnnulus c a (a + ((L+1 : ℕ) : ℝ))) :
      _root_.KnotHolonomy.ProofExecution20261113.OriginalSameSmoothLogNeckHasItsActualConstantIntegerPeriod.sameCurvatureSquare M x ≤ Cj * rawB x := by
    have hxB := hMain hx
    have hxO := hBO hxB
    have hEq : rawB x = nativeObservedEnergyDensity g B P x := Set.indicator_of_mem hxB _
    calc
      _ ≤ 8 * actualCommonNativeMatrixReadBound^2 * _root_.KnotHolonomy.ProofExecution20261113.OriginalUnitBallDilationPreservesItsActualFormFiberNorms.coordinateTwoSquare (originalF B P x) :=
        same_actual_adj_entries_native_square_bound B hO hB hxO
      _ ≤ 8 * actualCommonNativeMatrixReadBound^2 * (4 * Cg * rawB x) := by
        rw [hEq]
        exact mul_le_mul_of_nonneg_left (hGcmp x hxB) (by positivity)
      _ = (32 * actualCommonNativeMatrixReadBound^2 * Cg) * rawB x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [Cj]; linarith) (hRaw0 x)
  have hCellMass (i : Fin (L+1)) :
      (∫ x in sameLogAnnulus c (a + (i.val : ℝ)) (a + (i.val : ℝ)+1), rawB x) ≤ η.toReal := by
    let cell := sameLogAnnulus c (a + (i.val : ℝ)) (a + (i.val : ℝ)+1)
    have hm : MeasurableSet cell := (actual_middle_log_annulus_open _ _ _).measurableSet
    have hEnd : Real.exp (a + (i.val : ℝ)+1) < R := by
      rw [exp_nat_succ]
      have hval : ((i.val + 1 : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast i.isLt
      have hReal : a + ((i.val + 1 : ℕ) : ℝ) ≤ a + ((L + 1 : ℕ) : ℝ) := by linarith
      exact (Real.exp_le_exp.mpr hReal).trans_lt hComplete
    have hs : cell ⊆ actualClippedUnitLogShell c a R i.val := by
      intro x hx
      change ‖x-c‖ ∈ Ioo (Real.exp (a + (i.val : ℝ))) (Real.exp (a + (i.val : ℝ)+1)) at hx
      rw [← dist_eq_norm] at hx
      exact ⟨hx.1,hx.2.le,hx.2.trans hEnd⟩
    have hv : ENNReal.ofReal (∫ x in cell, rawB x) ≤ η := by
      rw [ofReal_integral_eq_lintegral_ofReal hRawInt.integrableOn (Filter.Eventually.of_forall hRaw0),
        ← hRead cell hm (hs.trans (actual_shell_inside_ring c a R i.val))]
      exact (measure_mono hs).trans
        (same_actual_clip_shell_bounded_by_grid_max c a R m (L+2) hClipped i.val)
    have h := ENNReal.toReal_mono hη hv
    rwa [ENNReal.toReal_ofReal (integral_nonneg hRaw0)] at h
  let collar : _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalLogAnnulusHasItsActualSignedChernSimonsStokes.OriginalOpenSmoothLogCollarInput c O M rawB a Cj η.toReal L t :=
    ⟨hO,hM,hMain.trans hBO,hRawM,hRaw0,hRawInt.integrableOn,hCj.le,
      ENNReal.toReal_nonneg,hMCurv,hCellMass,ht⟩
  have hStep (i : Fin L) : |sameLogRead c M (t i.succ) - sameLogRead c M (t i.castSucc)| ≤
      (Cj / (8 * Real.pi ^ 2)) * (2 * η.toReal) :=
    adjacent_actual_period_bound collar i.castSucc i.succ rfl
  obtain ⟨hConstant,hLast⟩ := period_constant_and_endpoint_gap
    (fun i => sameLogRead c M (t i)) k (576 * C * Cg) ((Cj / (8 * Real.pi ^ 2)) * 2)
    η.toReal hNear (fun i => (hStep i).trans_eq (by ring)) hLock
  have hGap : |sameLogRead c M (t (Fin.last L)) - sameLogRead c M (t 0)| ≤ 1152 * C * δ :=
    hLast.trans_eq (by dsimp [δ]; ring)
  have hLower : a < t 0 := by simpa using (ht 0).1
  have hUpper : t (Fin.last L) < a + ((L+1 : ℕ) : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one,Fin.val_last,add_assoc] using (ht (Fin.last L)).2
  have hStrict : t 0 < t (Fin.last L) := hMono (by
    change (0 : ℕ) < L
    exact hL)
  obtain ⟨hStInt,hStokes⟩ := _root_.KnotHolonomy.ProofExecution20261113.OriginalSamePhysicalLogAnnulusHasItsActualSignedChernSimonsStokes.the_same_log_annulus_between_actual_interior_spheres_has_its_signed_stokes
    c O M a (a + ((L+1 : ℕ) : ℝ)) (t 0) (t (Fin.last L))
    hO hM (hMain.trans hBO) hLower hStrict hUpper
  let middle := sameLogAnnulus c (t 0) (t (Fin.last L))
  have hMiddle : middle ⊆ O :=
    (actual_log_cutoff_set_inside_physical_ring c a R (t 0) (t (Fin.last L))
      hLower.le ((Real.exp_le_exp.mpr hUpper.le).trans hComplete.le)).trans hBO
  have hMidEq : EqOn (sameStokesIntegrand M) (actualOriginalSignedNativeNeckDensity B P) middle :=
    (same_actual_signed_collar_is_its_native_matrix_density B hO hB).mono hMiddle
  have hMidMeas := (actual_middle_log_annulus_open c (t 0) (t (Fin.last L))).measurableSet
  have hMidAE :
      sameStokesIntegrand M =ᵐ[(volume : Measure E4).restrict middle]
        actualOriginalSignedNativeNeckDensity B P := (ae_restrict_iff' hMidMeas).2
          (Filter.Eventually.of_forall hMidEq)
  obtain ⟨hl,hr,hTot⟩ := actual_minimum_grid_has_its_omitted_cap_mass c a R m L t hClipped ht
  refine ⟨t,k,ht,hMono,hFrame,fun i => ⟨(hSel i).1,(hSel i).2.1,hEnergy i,hE i⟩,
    (fun i => hRatio i.castSucc i.succ rfl),hGaugeAt,hStep,hConstant,hGap,hl,hr,hTot,?_⟩
  exact ⟨hStInt.congr hMidAE,hMidEq,hStokes.trans (integral_congr_ae hMidAE)⟩

private theorem actual_grid_sup_mass_cast (N L : ℕ) (S : ℕ → ℝ≥0∞) (h : N = L) :
    (⨆ i : Fin N, S i.val) = ⨆ i : Fin L, S i.val := by
  subst L
  rfl

/-- Same original returned least grid and physical measure, actual good sphere of each complete
cell in the uniform-small branch (when its same smooth collar is genuinely supplied), the
true weak degree lock, and signed interior Stokes. -/
theorem the_actual_returned_physical_log_neck_has_its_same_good_sphere_periods_and_caps :
    ExpectedWholeB2842 := by
  classical
  intro K₀ U θ g hK hUK hθ hg hp
  obtain ⟨Cg,hCg,hMetric⟩ := originalCompactMetric_uniform_curvature_bound K₀ g hK hg hp
  obtain ⟨ε,C,hε,hC,hGauge⟩ := actual_B2827_has_the_same_weak_gauge_on_each_chosen_physical_sphere
  let Cj : ℝ := 1 + 32 * actualCommonNativeMatrixReadBound^2 * Cg
  have hCj : 0 < Cj := by dsimp [Cj]; positivity
  refine ⟨ε,C,Cg,Cj,hε,hC,hCg,hCj,?_⟩
  intro A J m c r R raw cutoff hRad hDecision
  obtain ⟨K,ρ,hρ,hKlim,hBounds,hPart,hTraces,hBranch⟩ := hDecision
  let a := fun j => Real.log (r j)
  let M := fun j => ⨆ i : Fin (K j), (m j : Measure E4)
    (actualClippedUnitLogShell (c j) (a j) (R j) i.val)
  have hMassTransport (j L : ℕ) (h : K j = L+2) :
      M j = ⨆ i : Fin (L+2), (m j : Measure E4) (actualClippedUnitLogShell (c j) (a j) (R j) i.val) :=
    actual_grid_sup_mass_cast (K j) (L+2)
      (fun i => (m j : Measure E4) (actualClippedUnitLogShell (c j) (a j) (R j) i)) h
  have hRing (j : ℕ) : actualLogCoreRing (c j) (a j) (R j) =
      Metric.ball (c j) (R j) \ Metric.closedBall (c j) (r j) := by
    have hExp : Real.exp (a j) = r j := Real.exp_log (hRad j).1
    ext x
    simp only [actualLogCoreRing,Set.mem_ofPred_eq,hExp,Set.mem_sdiff,Metric.mem_ball,
      Metric.mem_closedBall,not_le,and_comm]
  have hBand (j : ℕ) : actualLogCoreRing (c j) (a j) (R j) ⊆ U := by
    intro x hx
    rw [hRing j,(hPart j).2.1] at hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact ((hPart j).2.2.2 i.val).1 hi
  refine ⟨K,hKlim,hBounds,?_,?_⟩
  · intro j L hKL t ht
    have hR : R j ≤ Real.exp (a j + ((L+2 : ℕ) : ℝ)) := by
      simpa only [hKL] using (hBounds j).2.2.1
    change (m j : Measure E4) (actualLeftClippedEndCap (c j) (a j) (R j) (t 0)) ≤ M j ∧
      (m j : Measure E4) (actualRightClippedEndCap (c j) (a j) (R j) (t (Fin.last L))) ≤ 2 * M j ∧
      (m j : Measure E4) (actualLeftClippedEndCap (c j) (a j) (R j) (t 0)) +
        (m j : Measure E4) (actualRightClippedEndCap (c j) (a j) (R j) (t (Fin.last L))) ≤ 3 * M j
    rw [hMassTransport j L hKL]
    exact actual_minimum_grid_has_its_omitted_cap_mass (c j) (a j) (R j) (m j) L t hR ht
  rcases hBranch with hSmall | hLarge
  · refine Or.inr ⟨hSmall,?_⟩
    have hFine : Tendsto (fun j => 576 * (Cg * (M j).toReal)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (576:ℝ))).mul
        ((tendsto_const_nhds (x := Cg)).mul hSmall.1)
    let T := 2 * (576 * C * Cg) + (Cj / (8 * Real.pi ^ 2)) * 2
    have hT : Tendsto (fun j => T * (M j).toReal) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := T)).mul hSmall.1
    have hGeo := (tendsto_atTop.1 hKlim) 3
    filter_upwards [hGeo,hFine.eventually_lt_const (sq_pos_of_pos hε),
      hT.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with j hN hTiny hLock
    intro O B hSmooth
    let L := K j - 2
    have hL : 0 < L := by dsimp [L]; omega
    have hKL : K j = L+2 := by dsimp [L]; omega
    refine ⟨L,hL,hKL,?_⟩
    have hComplete : Real.exp (a j + ((L+1 : ℕ) : ℝ)) < R j := by
      simpa only [hKL,show L+2-1=L+1 by omega] using (hBounds j).2.1
    have hClip : R j ≤ Real.exp (a j + ((L+2 : ℕ) : ℝ)) := by
      simpa only [hKL] using (hBounds j).2.2.1
    have hMassEq := hMassTransport j L hKL
    rw [hMassEq] at hTiny hLock
    change SameActualSelectedNeckPeriodStage (c j) (a j) (R j) (m j) L (M j) B Cg C Cj
    rw [hMassEq]
    have hMax : (⨆ i : Fin (L+2), (m j : Measure E4)
        (actualClippedUnitLogShell (c j) (a j) (R j) i.val)) ≠ ⊤ := by
      rw [← hMassEq]
      exact (hBounds j).2.2.2
    exact actual_same_finite_log_stage_locks_its_original_weak_degrees
      K₀ U θ g hg hp hUK hθ (c j) (a j) (R j) L hL (m j) (ρ j) (A j) (J j)
      (hρ j).2.1 (hρ j).2.2 (hBand j) hComplete hClip O B hSmooth
      ε C Cg hC hCg hMetric hGauge hMax hTiny.le hLock
  · exact Or.inl hLarge

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalLogNeckHasItsActualGoodSpherePeriodsAndCaps
