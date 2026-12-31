import KnotHolonomy.ProofExecution20261113.OriginalFixedNativeFrameReadsConnectionDifferenceAndBothCurvatures
import KnotHolonomy.ProofExecution20261113.OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Function MeasureTheory Bundle Manifold Module
open scoped _root_.Topology ContDiff MeasureTheory ENNReal Matrix Matrix.Norms.Elementwise Manifold BigOperators Bundle InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofExecution20261113
open OriginalSameNativeRelativeThreeFormGluesOnTheRawComplement
open OriginalMetricVolumeRankTwoBoxesSupplyTheirActualPhysicalBulk.NativeWitnessAuxiliary
open OriginalNativeCurvaturePairHasItsActualSignedPhysicalBoxTransgression
open OriginalNativeAngularCurvatureSquareHasItsActualNormalFiberChernCoefficient
open OriginalFixedNativeFrameReadsConnectionDifferenceAndBothCurvatures
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalTheReferenceNormalFrameSuppliesTheActualAbelianRows

universe u

/-- Work in the model before applying the bundle trivialization. The
nonzero normal pair is precisely what allows division by the squared radius. -/
private theorem radiusIdentities (z : Model 4)
    (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) :
    0 < normalRadius z ∧
    (z 2) ^ 2 + (z 3) ^ 2 = normalRadius z ^ 2 := by
  have hs : 0 < (z 2) ^ 2 + (z 3) ^ 2 := by
    by_cases hx : z 2 = 0
    · have hy : z 3 ≠ 0 := fun h => hn ⟨hx, h⟩
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  exact ⟨Real.sqrt_pos.2 hs, (Real.sq_sqrt hs.le).symm⟩

private theorem basisEntry (i k : Fin 4) :
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (E i) k = if k = i then 1 else 0 := by
  intro E
  change (EuclideanSpace.basisFun (Fin 4) ℝ i) k = _
  rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]

/-- Read all four coefficients, without requiring differentiability of
the base term. Only its value at the given footpoint enters this step. -/
private theorem connectionEntries (z : Model 4) (omega : ℝ)
    (b : Model 2 →L[ℝ] ℝ)
    (hs : (z 2) ^ 2 + (z 3) ^ 2 = normalRadius z ^ 2) :
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let a := fun i : Fin 4 =>
      b (baseCoordinates (E i)) - omega * angularCoefficient z (E i)
    a 0 = b (EuclideanSpace.basisFun (Fin 2) ℝ 0) ∧
    a 1 = b (EuclideanSpace.basisFun (Fin 2) ℝ 1) ∧
    a 2 = omega * z 3 / normalRadius z ^ 2 ∧
    a 3 = -(omega * z 2 / normalRadius z ^ 2) := by
  intro E a
  have h (i k : Fin 4) : (E i) k = if k = i then 1 else 0 :=
    basisEntry i k
  have hb₀ : baseCoordinates (E 0) =
      EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
    simp [baseCoordinates, h]
  have hb₁ : baseCoordinates (E 1) =
      EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    simp [baseCoordinates, h]
  have hb₂ : baseCoordinates (E 2) = 0 := by
    simp [baseCoordinates, h]
  have hb₃ : baseCoordinates (E 3) = 0 := by
    simp [baseCoordinates, h]
  have ht₀ : angularCoefficient z (E 0) = 0 := by
    simp [angularCoefficient, h]
  have ht₁ : angularCoefficient z (E 1) = 0 := by
    simp [angularCoefficient, h]
  have ht₂ : angularCoefficient z (E 2) = -(z 3) / normalRadius z ^ 2 := by
    simp only [angularCoefficient, hs, h]
    norm_num
  have ht₃ : angularCoefficient z (E 3) = z 2 / normalRadius z ^ 2 := by
    simp only [angularCoefficient, hs, h]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [a, hb₀, ht₀]
  · simp [a, hb₁, ht₁]
  · dsimp only [a]
    rw [hb₂, ht₂, map_zero]
    ring
  · dsimp only [a]
    rw [hb₃, ht₃, map_zero]
    ring

/-- The two normal columns recover the radial and positive angular
directions. The minus sign is from the subtracted residue term. -/
private theorem radialAndAngular (x y r omega a₂ a₃ : ℝ)
    (hr : 0 < r) (hs : x ^ 2 + y ^ 2 = r ^ 2)
    (h₂ : a₂ = omega * y / r ^ 2)
    (h₃ : a₃ = -(omega * x / r ^ 2)) :
    a₂ * x + a₃ * y = 0 ∧
    a₂ * (-y) + a₃ * x = -omega := by
  rw [h₂, h₃]
  constructor
  · ring
  · calc
      omega * y / r ^ 2 * (-y) + -(omega * x / r ^ 2) * x =
          -omega * ((x ^ 2 + y ^ 2) / r ^ 2) := by ring
      _ = -omega := by rw [hs, div_self (pow_ne_zero 2 hr.ne'), mul_one]

/-- Keep the ordered entry for transgression, and also locate the
support of the entire skew coefficient matrix. -/
private theorem curvatureEntries (F : ℝ) :
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let f := fun i j : Fin 4 => F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)
    f 0 1 = F ∧
    (∀ i j, i < j → 2 ≤ j → f i j = 0) ∧
    (∀ i j, f i j = -f j i) ∧
    (∀ i j, f i j ≠ 0 → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  intro E f
  have h (i k : Fin 4) : (E i) k = if k = i then 1 else 0 :=
    basisEntry i k
  have h01 : f 0 1 = F := by
    simp [f, h]
  have hvan (i j : Fin 4) (hj : 2 ≤ j) : f i j = 0 := by
    have h₀ : (0 : Fin 4) ≠ j := by omega
    have h₁ : (1 : Fin 4) ≠ j := by omega
    dsimp only [f]
    rw [h j 0, h j 1, ite_eq_right h₀, ite_eq_right h₁, mul_zero, mul_zero, sub_zero, mul_zero]
  have hskew (i j : Fin 4) : f i j = -f j i := by
    dsimp only [f]
    ring
  refine ⟨h01, fun i j _ hj => hvan i j hj, hskew, ?_⟩
  intro i j hne
  have hi : i < 2 := by
    by_contra! hi
    exact hne (by rw [hskew, hvan j i hi, neg_zero])
  have hj : j < 2 := by
    by_contra! hj
    exact hne (hvan i j hj)
  have hd : i ≠ j := by
    intro hij
    subst j
    apply hne
    dsimp only [f]
    ring
  omega

/-- Conversion to matrices preserves the two normal linear combinations.
The calculation needs only the column identities on the chosen frame. -/
private theorem matrixDirections (x y omega : ℝ)
    (a : Fin 4 → ℝ) (H : RankMatrix) (D : Fin 4 → RankMatrix)
    (hD : ∀ i, D i = a i • H)
    (hrad : a 2 * x + a 3 * y = 0)
    (hang : a 2 * (-y) + a 3 * x = -omega) :
    x • D 2 + y • D 3 = 0 ∧
    (-y) • D 2 + x • D 3 = (-omega) • H := by
  have hsum (u v : ℝ) :
      u • D 2 + v • D 3 = (a 2 * u + a 3 * v) • H := by
    rw [hD 2, hD 3, smul_smul, smul_smul]
    rw [← add_smul, mul_comm u, mul_comm v]
  constructor
  · rw [hsum, hrad, zero_smul]
  · rw [hsum, hang]

/-- Recover the magnitude of the residue even when one normal component
vanishes. No nonzero assumption on the holonomy parameter is needed. -/
private theorem normalSquare (x y r omega a₂ a₃ : ℝ)
    (hr : 0 < r) (hs : x ^ 2 + y ^ 2 = r ^ 2)
    (h₂ : a₂ = omega * y / r ^ 2)
    (h₃ : a₃ = -(omega * x / r ^ 2)) :
    a₂ ^ 2 + a₃ ^ 2 = omega ^ 2 / r ^ 2 ∧
    (a₂ = 0 ∧ a₃ = 0 ↔ omega = 0) := by
  have heq : a₂ ^ 2 + a₃ ^ 2 = omega ^ 2 / r ^ 2 := by
    rw [h₂, h₃]
    calc
      (omega * y / r ^ 2) ^ 2 + (-(omega * x / r ^ 2)) ^ 2 =
          (omega ^ 2 / r ^ 2) * ((x ^ 2 + y ^ 2) / r ^ 2) := by ring
      _ = omega ^ 2 / r ^ 2 := by
        rw [hs, div_self (pow_ne_zero 2 hr.ne'), mul_one]
  refine ⟨heq, ?_⟩
  constructor
  · rintro ⟨ha, hb⟩
    have h := (radialAndAngular x y r omega a₂ a₃ hr hs h₂ h₃).2
    rw [ha, hb, zero_mul, zero_mul, add_zero] at h
    exact neg_eq_zero.mp h.symm
  · intro ho
    simp [h₂, h₃, ho]

/-- Pair the actual residue with a radial covector. This determines
the oriented normal minor that accompanies the horizontal curvature.
The orthogonality statement also applies when the radial derivative
vanishes, including either boundary of a smooth cutoff shell. -/
private theorem normalMinor (x y r omega a₂ a₃ : ℝ)
    (hr : 0 < r) (hs : x ^ 2 + y ^ 2 = r ^ 2)
    (h₂ : a₂ = omega * y / r ^ 2)
    (h₃ : a₃ = -(omega * x / r ^ 2)) :
    ∀ s : ℝ,
      let d₂ := s * x / r
      let d₃ := s * y / r
      d₂ * a₂ + d₃ * a₃ = 0 ∧
      d₂ * a₃ - d₃ * a₂ = -(omega * (s / r)) ∧
      d₂ ^ 2 + d₃ ^ 2 = s ^ 2 := by
  intro s d₂ d₃
  obtain ⟨hrad, hang⟩ := radialAndAngular x y r omega a₂ a₃ hr hs h₂ h₃
  have hnorm : d₂ ^ 2 + d₃ ^ 2 = s ^ 2 := by
    calc
      d₂ ^ 2 + d₃ ^ 2 = s ^ 2 * ((x ^ 2 + y ^ 2) / r ^ 2) := by
        dsimp only [d₂, d₃]
        ring
      _ = s ^ 2 := by rw [hs, div_self (pow_ne_zero 2 hr.ne'), mul_one]
  refine ⟨?_, ?_, hnorm⟩
  · calc
      d₂ * a₂ + d₃ * a₃ = (a₂ * x + a₃ * y) * (s / r) := by
        dsimp only [d₂, d₃]
        ring
      _ = 0 := by rw [hrad, zero_mul]
  · calc
      d₂ * a₃ - d₃ * a₂ = (a₂ * (-y) + a₃ * x) * (s / r) := by
        dsimp only [d₂, d₃]
        ring
      _ = -(omega * (s / r)) := by rw [hang, neg_mul]

theorem theReferenceNormalFrameSuppliesTheActualAbelianRows :
∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA : ASDClosedGraph.TwoForm S.bundle),
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val FA →
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (C : AdaptedNormalChart S.completion) (z : Model 4)
      (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
      (b' : Model 2 → Model 2 →L[ℝ] ℝ),
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := normalCurvatureRead b' (baseCoordinates z)
    let r := normalRadius z
    ∀ H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q,
    H₀ ^ 2 = -1 →
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (FA q ![w i,w j]) =
        (F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H₀) →
    (∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection S.bundle),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q →
      S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
        ((b' (baseCoordinates z) (baseCoordinates (E i)) -
          omega * angularCoefficient z (E i)) • H₀) (σ q)) →
    let x₀ := originalRelativeNativeChartCenter q
    let J := originalRelativeActualCenterTangentEquiv S.bundle q
    let A₀ := originalNativeMatrixColumn S.bundle S.reference q
    let B₀ := originalNativeMatrixColumn S.bundle B q
    let P := fun u : TangentSpace (𝓡 4) q =>
      ∑ l : Fin 4, (J.symm u) l • (A₀ l x₀ - B₀ l x₀)
    let L := fun (D : RankForm) (u v : TangentSpace (𝓡 4) q) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv D l m x₀
    let a := fun i : Fin 4 =>
      b' (baseCoordinates z) (baseCoordinates (E i)) - omega * angularCoefficient z (E i)
    let f := fun i j : Fin 4 => F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)
    0 < r ∧ (z 2) ^ 2 + (z 3) ^ 2 = r ^ 2 ∧
    f 0 1 = F ∧ (∀ i j, i < j → 2 ≤ j → f i j = 0) ∧
    a 2 = omega * z 3 / r ^ 2 ∧ a 3 = -(omega * z 2 / r ^ 2) ∧
    a 0 = b' (baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 0) ∧
    a 1 = b' (baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 1) ∧
    (∀ i j, f i j = -f j i) ∧
    (∀ i j, f i j ≠ 0 → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧
    (a 2 * z 2 + a 3 * z 3 = 0) ∧
    (a 2 * (-z 3) + a 3 * z 2 = -omega) ∧
    a 2 ^ 2 + a 3 ^ 2 = omega ^ 2 / r ^ 2 ∧
    (a 2 = 0 ∧ a 3 = 0 ↔ omega = 0) ∧
    (∀ s : ℝ,
      let d₂ := s * z 2 / r
      let d₃ := s * z 3 / r
      d₂ * a 2 + d₃ * a 3 = 0 ∧
      d₂ * a 3 - d₃ * a 2 = -(omega * (s / r)) ∧
      d₂ ^ 2 + d₃ ^ 2 = s ^ 2) ∧
    ∃ H : RankMatrix,
      (Matrix.trace (H * H)).re = -2 ∧
      (∀ i, P (w i) = a i • H) ∧
      (∀ i j, i < j → L A₀ (w i) (w j) = f i j • H) ∧
      (∀ i j, i < j → L B₀ (w i) (w j) = 0) ∧
      L A₀ (w 0) (w 1) = F • H ∧
      (∀ i j, i < j → 2 ≤ j → L A₀ (w i) (w j) = 0) ∧
      z 2 • P (w 2) + z 3 • P (w 3) = 0 ∧
      (-z 3) • P (w 2) + z 2 • P (w 3) = (-omega) • H := by
  intro K d ν omega S B FA hFA hFB C z hz hn b' q E w F r H₀ hsq hcurv hdiff
    x₀ J A₀ B₀ P L a f
  obtain ⟨hr, hs⟩ := radiusIdentities z hn
  obtain ⟨ha₀, ha₁, ha₂, ha₃⟩ :=
    connectionEntries z omega (b' (baseCoordinates z)) hs
  obtain ⟨hf, hv, hsk, hsupport⟩ := curvatureEntries F
  obtain ⟨hrad, hang⟩ :=
    radialAndAngular (z 2) (z 3) r omega (a 2) (a 3) hr hs ha₂ ha₃
  obtain ⟨hsize, hzero⟩ :=
    normalSquare (z 2) (z 3) r omega (a 2) (a 3) hr hs ha₂ ha₃
  have hminor :=
    normalMinor (z 2) (z 3) r omega (a 2) (a 3) hr hs ha₂ ha₃
  have hflat : (0 : ASDClosedGraph.TwoForm S.bundle) q = 0 := rfl
  obtain ⟨H, htrace, hP, hA, hB⟩ :=
    the_fixed_native_frame_reads_connection_difference_and_both_curvatures
      S S.reference B FA 0 hFA hFB q w F H₀ (b' (baseCoordinates z)) z
      hflat hsq hcurv hdiff
  have hPA : ∀ i, P (w i) = a i • H := hP
  have hLA : ∀ i j, i < j → L A₀ (w i) (w j) = f i j • H := hA
  have h01 : L A₀ (w 0) (w 1) = F • H := by
    have he : f 0 1 = F := hf
    rw [hLA 0 1 (by decide), he]
  have hvan : ∀ i j, i < j → 2 ≤ j → L A₀ (w i) (w j) = 0 := by
    intro i j hij hj
    have he : f i j = 0 := hv i j hij hj
    rw [hLA i j hij, he, zero_smul]
  obtain ⟨hPr, hPt⟩ :=
    matrixDirections (z 2) (z 3) omega a H (fun i => P (w i)) hPA hrad hang
  exact ⟨hr, hs, hf, hv, ha₂, ha₃, ha₀, ha₁, hsk, hsupport,
    hrad, hang, hsize, hzero, hminor, H, htrace, hPA, hLA, hB, h01, hvan, hPr, hPt⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d ν omega)
    (B : ASDConfiguration.SmoothSU2Connection S.bundle)
    (FA : ASDClosedGraph.TwoForm S.bundle),
    ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val FA →
    ASDClosedGraph.CurvatureRepresents S.bundle B.val.val 0 →
    ∀ (C : AdaptedNormalChart S.completion) (z : Model 4)
      (hz : z ∈ C.chart.source) (hn : ¬ (z 2 = 0 ∧ z 3 = 0))
      (b' : Model 2 → Model 2 →L[ℝ] ℝ),
    let q := normalChartPoint S.completion C z hz hn
    let E := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    let w := fun i : Fin 4 => normalChartVector S.completion C z hz hn (E i)
    let F := normalCurvatureRead b' (baseCoordinates z)
    let r := normalRadius z
    ∀ H₀ : S.bundle.Fiber q →L[ℂ] S.bundle.Fiber q,
    H₀ ^ 2 = -1 →
    (∀ i j : Fin 4, i < j →
      ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (FA q ![w i,w j]) =
        (F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)) • H₀) →
    (∀ (i : Fin 4) (σ : ASDAdjoint.OriginalSection S.bundle),
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model S.bundle.Fiber)) q →
      S.reference.val.val σ q (w i) - B.val.val σ q (w i) =
        ((b' (baseCoordinates z) (baseCoordinates (E i)) -
          omega * angularCoefficient z (E i)) • H₀) (σ q)) →
    let x₀ := originalRelativeNativeChartCenter q
    let J := originalRelativeActualCenterTangentEquiv S.bundle q
    let A₀ := originalNativeMatrixColumn S.bundle S.reference q
    let B₀ := originalNativeMatrixColumn S.bundle B q
    let P := fun u : TangentSpace (𝓡 4) q =>
      ∑ l : Fin 4, (J.symm u) l • (A₀ l x₀ - B₀ l x₀)
    let L := fun (D : RankForm) (u v : TangentSpace (𝓡 4) q) =>
      ∑ l : Fin 4, ∑ m : Fin 4, ((J.symm u) l * (J.symm v) m) • rank_curv D l m x₀
    let a := fun i : Fin 4 =>
      b' (baseCoordinates z) (baseCoordinates (E i)) - omega * angularCoefficient z (E i)
    let f := fun i j : Fin 4 => F * ((E i) 0 * (E j) 1 - (E i) 1 * (E j) 0)
    0 < r ∧ (z 2) ^ 2 + (z 3) ^ 2 = r ^ 2 ∧
    f 0 1 = F ∧ (∀ i j, i < j → 2 ≤ j → f i j = 0) ∧
    a 2 = omega * z 3 / r ^ 2 ∧ a 3 = -(omega * z 2 / r ^ 2) ∧
    a 0 = b' (baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 0) ∧
    a 1 = b' (baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ 1) ∧
    (∀ i j, f i j = -f j i) ∧
    (∀ i j, f i j ≠ 0 → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧
    (a 2 * z 2 + a 3 * z 3 = 0) ∧
    (a 2 * (-z 3) + a 3 * z 2 = -omega) ∧
    a 2 ^ 2 + a 3 ^ 2 = omega ^ 2 / r ^ 2 ∧
    (a 2 = 0 ∧ a 3 = 0 ↔ omega = 0) ∧
    (∀ s : ℝ,
      let d₂ := s * z 2 / r
      let d₃ := s * z 3 / r
      d₂ * a 2 + d₃ * a 3 = 0 ∧
      d₂ * a 3 - d₃ * a 2 = -(omega * (s / r)) ∧
      d₂ ^ 2 + d₃ ^ 2 = s ^ 2) ∧
    ∃ H : RankMatrix,
      (Matrix.trace (H * H)).re = -2 ∧
      (∀ i, P (w i) = a i • H) ∧
      (∀ i j, i < j → L A₀ (w i) (w j) = f i j • H) ∧
      (∀ i j, i < j → L B₀ (w i) (w j) = 0) ∧
      L A₀ (w 0) (w 1) = F • H ∧
      (∀ i j, i < j → 2 ≤ j → L A₀ (w i) (w j) = 0) ∧
      z 2 • P (w 2) + z 3 • P (w 3) = 0 ∧
      (-z 3) • P (w 2) + z 2 • P (w 3) = (-omega) • H := theReferenceNormalFrameSuppliesTheActualAbelianRows.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheReferenceNormalFrameSuppliesTheActualAbelianRows
