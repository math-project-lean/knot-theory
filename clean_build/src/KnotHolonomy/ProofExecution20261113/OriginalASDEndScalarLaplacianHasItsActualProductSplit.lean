import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarHasItsLiteralTimeDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHasItsPureSpatialTimeProductChart

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit

universe u

open KnotHolonomy.Family.KnotComplement
open scoped Matrix.Norms.Elementwise

set_option linter.style.haveILetI false

private def recordBoundary (stage : String) : IO Unit := do
  let text := s!"B1041_BOUNDARY {stage} {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn text
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1c40a6f80b96_B1041_LIVE.log" .append fun log => do
      log.putStrLn text
      log.flush

run_cmd recordBoundary "IMPORTS_READY"

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

private abbrev bframe (K : Representative) (z₀ : Circle) (p : Complement K) (i : Fin 3) :=
  complementCoordinateFrame K z₀ p (Pi.single i (1 : ℝ))

private def raisedEntries (K : Representative) (ν : ℝ) (z₀ : Circle) (p : Complement K) : Mat3 :=
  fun i j => nativeCoordinateCovector K z₀ p j (nativeConeRaisedCoordinate K ν z₀ p i)

private theorem raisedEntries_mul_gram (K : Representative) {ν : ℝ} (hν : ν ≠ 0)
    (z₀ : Circle) (p : Complement K) :
    raisedEntries K ν z₀ p * patchedConeCoordinateGram K ν z₀ p = 1 := by
  ext i j
  have hs := patchedConeInner_sharp K hν z₀ p
    (nativeCoordinateCovector K z₀ p i) (bframe K z₀ p j)
  change patchedConeInner K ν p (nativeConeRaisedCoordinate K ν z₀ p i) (bframe K z₀ p j) = _ at hs
  have hr := nativeCoordinateFrame_expansion K z₀ p (nativeConeRaisedCoordinate K ν z₀ p i)
  have hh := congrArg (fun u : TangentSpace (𝓡 3) p => patchedConeInner K ν p u (bframe K z₀ p j)) hr
  have hSum : (∑ k : Fin 3, raisedEntries K ν z₀ p i k * patchedConeCoordinateGram K ν z₀ p k j) =
      patchedConeInner K ν p (nativeConeRaisedCoordinate K ν z₀ p i) (bframe K z₀ p j) := by
    rw [← hh]
    simp only [Fin.sum_univ_three, patchedConeInner_add_left, patchedConeInner_smul_left]
    rfl
  rw [Matrix.mul_apply, hSum, hs]
  change (mvfderiv (𝓡 3) (complementCoordinates K z₀) p (bframe K z₀ p j)) i = _
  rw [complementCoordinateFrame_velocity]
  simp [Pi.single_apply, Matrix.one_apply]

run_cmd recordBoundary "RAISED_FRAME_INVERSE_CHECKED"

private theorem raised_entry_smooth (K : Representative) {ν : ℝ} (hν : ν ≠ 0)
    (z₀ : Circle) (i j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞
      (fun p : Complement K => nativeCoordinateCovector K z₀ p j (nativeConeRaisedCoordinate K ν z₀ p i)) := by
  let c (a k : Fin 3) (p : Complement K) :=
    nativeCoordinateCovector K z₀ p a (patchedConeFrame K ν z₀ p k)
  have h (p : Complement K) :
      nativeCoordinateCovector K z₀ p j (nativeConeRaisedCoordinate K ν z₀ p i) =
        ∑ k : Fin 3, c i k p * c j k p := by
    rw [nativeConeRaisedCoordinate_eq_frameSum K hν, map_sum]
    simp only [map_smul, smul_eq_mul]
    rfl
  rw [funext h]
  apply ContMDiff.sum
  intro k _
  exact (nativeConeRaisedCoordinateCoefficient_contMDiff K hν z₀ i k).mul
    (nativeConeRaisedCoordinateCoefficient_contMDiff K hν z₀ j k)
run_cmd recordBoundary "RAISED_ENTRY_SMOOTH_CHECKED"

private theorem raisedEntries_smooth (K : Representative) {ν : ℝ} (hν : ν ≠ 0)
    (z₀ : Circle) : ContMDiff (𝓡 3) 𝓘(ℝ,Mat3) ∞ (raisedEntries K ν z₀) := by
  change ContMDiff (𝓡 3) 𝓘(ℝ,Fin 3 → Fin 3 → ℝ) ∞
    (fun p : Complement K => fun i j => nativeCoordinateCovector K z₀ p j (nativeConeRaisedCoordinate K ν z₀ p i))
  exact contMDiff_pi_space.mpr fun i => contMDiff_pi_space.mpr fun j => raised_entry_smooth K hν z₀ i j

run_cmd recordBoundary "RAISED_MATRIX_SMOOTH_CHECKED"
private theorem coordinateGram_smooth (K : Representative) (ν : ℝ) (z₀ : Circle) :
    ContMDiff (𝓡 3) 𝓘(ℝ,Mat3) ∞ (patchedConeCoordinateGram K ν z₀) := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ,ℝ) ∞ (complementFrameScale K z₀) := by
    simpa only [inv_inv] using (complementFrameScale_inv_contMDiff K z₀).inv₀
      (fun p => inv_ne_zero (complementFrameScale_pos K z₀ p).ne')
  have h := (hs.pow 2).smul (patchedConeGram_contMDiff K ν z₀)
  exact h.congr (fun p => patchedConeCoordinateGram_eq_scale K ν z₀ p)

private theorem gram_density_square (K : Representative) {ν : ℝ} (hν : ν ≠ 0)
    (z₀ : Circle) (p : Complement K) :
    (nativeConeCoordinateDensity K ν z₀ p)^2 = (patchedConeCoordinateGram K ν z₀ p).det := by
  have hn : 0 < (patchedConeCoordinateGram K ν z₀ p).det := by
    have hρ := nativeConeCoordinateDensity_pos K hν z₀ p
    rw [nativeConeCoordinateDensity_eq_sqrt_det] at hρ
    exact Real.sqrt_pos.mp hρ
  rw [nativeConeCoordinateDensity_eq_sqrt_det, Real.sq_sqrt hn.le]
private theorem mvderiv_sum_three {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Representative) (f : Fin 3 → Complement K → F) (p : Complement K)
    (hf : ∀ i, MDifferentiableAt (𝓡 3) 𝓘(ℝ,F) (f i) p)
    (v : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3) (fun q => ∑ i : Fin 3, f i q) p v =
      ∑ i : Fin 3, mvfderiv (𝓡 3) (f i) p v := by
  simp only [Fin.sum_univ_three]
  change mvfderiv (𝓡 3) (f 0 + f 1 + f 2) p v = _
  rw [mvfderiv_add ((hf 0).add (hf 1)) (hf 2), mvfderiv_add (hf 0) (hf 1)]
  rfl

private theorem mvderiv_mat_entry (K : Representative) (F : Complement K → Mat3)
    (p : Complement K) (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ,Mat3) F p)
    (v : TangentSpace (𝓡 3) p) (i j : Fin 3) :
    mvfderiv (𝓡 3) (fun x => F x i j) p v = mvfderiv (𝓡 3) F p v i j := by
  let row : Mat3 →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.proj i
  let col : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let L := col.comp row
  exact DFunLike.congr_fun (clm_mvfderiv_comp (𝓡 3) L hF) v

run_cmd recordBoundary "MATRIX_ENTRY_DERIVATIVE_CHECKED"

private theorem mvderiv_mat_mul (K : Representative) (F H : Complement K → Mat3)
    (p : Complement K)
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ,Mat3) ∞ F)
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ,Mat3) ∞ H)
    (v : TangentSpace (𝓡 3) p) :
    Matrix.of (mvfderiv (𝓡 3) (fun q => F q * H q) p v) =
      Matrix.of (mvfderiv (𝓡 3) F p v) * H p + F p * Matrix.of (mvfderiv (𝓡 3) H p v) := by
  have h₁ (i j : Fin 3) := ((contMDiff_pi_space.mp (contMDiff_pi_space.mp hF i) j) p).mdifferentiableAt (by simp)
  have h₂ (i j : Fin 3) := ((contMDiff_pi_space.mp (contMDiff_pi_space.mp hH i) j) p).mdifferentiableAt (by simp)
  have hProd : ContMDiff (𝓡 3) 𝓘(ℝ,Mat3) ∞ (fun q => F q * H q) := by
    apply contMDiff_pi_space.mpr
    intro i
    apply contMDiff_pi_space.mpr
    intro j
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    exact (((contMDiff_pi_space.mp (contMDiff_pi_space.mp hF i) 0).mul
        (contMDiff_pi_space.mp (contMDiff_pi_space.mp hH 0) j)).add
      ((contMDiff_pi_space.mp (contMDiff_pi_space.mp hF i) 1).mul
        (contMDiff_pi_space.mp (contMDiff_pi_space.mp hH 1) j))).add
      ((contMDiff_pi_space.mp (contMDiff_pi_space.mp hF i) 2).mul
        (contMDiff_pi_space.mp (contMDiff_pi_space.mp hH 2) j))
  ext i j
  change mvfderiv (𝓡 3) (fun q => F q * H q) p v i j =
    (Matrix.of (mvfderiv (𝓡 3) F p v) * H p + F p * Matrix.of (mvfderiv (𝓡 3) H p v)) i j
  rw [← mvderiv_mat_entry K _ p ((hProd p).mdifferentiableAt (by simp))]
  simp only [Matrix.mul_apply,Matrix.add_apply, Matrix.of_apply]
  rw [mvderiv_sum_three K (fun k q => F q i k * H q k j) p (fun k => (h₁ i k).mul (h₂ k j))]
  simp_rw [mvfderiv_fun_mul (h₁ i _) (h₂ _ j), add_apply,
    smul_apply, smul_eq_mul]
  simp_rw [mvderiv_mat_entry K F p ((hF p).mdifferentiableAt (by simp)),
    mvderiv_mat_entry K H p ((hH p).mdifferentiableAt (by simp))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring
run_cmd recordBoundary "MATRIX_PRODUCT_DERIVATIVE_CHECKED"

private theorem density_row_derivative (K : Representative) {ν : ℝ} (hν : ν ≠ 0)
    (z₀ : Circle) (p : Complement K) (Γ : Fin 3 → Mat3)
    (hΓ : ∀ i k j, Γ i k j = Γ k i j)
    (hMetric : ∀ i,
      Matrix.of (mvfderiv (𝓡 3) (patchedConeCoordinateGram K ν z₀) p (bframe K z₀ p i)) =
        Γ i * patchedConeCoordinateGram K ν z₀ p + patchedConeCoordinateGram K ν z₀ p * (Γ i)ᵀ)
    (j : Fin 3) :
    (nativeConeCoordinateDensity K ν z₀ p)⁻¹ *
      ∑ i : Fin 3, mvfderiv (𝓡 3)
        (fun q => nativeConeCoordinateDensity K ν z₀ q * raisedEntries K ν z₀ q i j) p
          (bframe K z₀ p i) =
      -(∑ i : Fin 3, ∑ k : Fin 3, raisedEntries K ν z₀ p i k * Γ i k j) := by
  let G := patchedConeCoordinateGram K ν z₀
  let L := raisedEntries K ν z₀
  let ρ := nativeConeCoordinateDensity K ν z₀
  let u := bframe K z₀ p
  let dg (i : Fin 3) : Mat3 := Matrix.of (mvfderiv (𝓡 3) G p (u i))
  let dl (i : Fin 3) : Mat3 := Matrix.of (mvfderiv (𝓡 3) L p (u i))
  have hmetric (i : Fin 3) : dg i = Γ i * G p + G p * (Γ i)ᵀ := hMetric i
  have hLG (q : Complement K) : L q * G q = 1 := raisedEntries_mul_gram K hν z₀ q
  have hGL : G p * L p = 1 := by
    have hDet : IsUnit (G p).det := isUnit_iff_ne_zero.mpr (Matrix.det_ne_zero_of_left_inverse (hLG p))
    rw [← Matrix.inv_eq_left_inv (hLG p), Matrix.mul_nonsing_inv _ hDet]
  have hG := coordinateGram_smooth K ν z₀
  have hL := raisedEntries_smooth K hν z₀
  have hρ := nativeConeCoordinateDensity_contMDiff K hν z₀
  have hρne : ρ p ≠ 0 := (nativeConeCoordinateDensity_pos K hν z₀ p).ne'
  have hTrace (i : Fin 3) : Matrix.trace (L p * dg i) = 2 * Matrix.trace (Γ i) := by
    have ht : Matrix.trace (L p * (Γ i * G p)) = Matrix.trace (Γ i) := by
      rw [Matrix.trace_mul_comm (L p) (Γ i * G p), Matrix.mul_assoc, hGL, Matrix.mul_one]
    rw [hmetric, Matrix.mul_add, Matrix.trace_add, ht, ← Matrix.mul_assoc, hLG,
      Matrix.one_mul, Matrix.trace_transpose]
    ring
  have hdensity (i : Fin 3) :
      mvfderiv (𝓡 3) ρ p (u i) = ρ p * Matrix.trace (Γ i) := by
    have hs (q : Complement K) : ρ q * ρ q = (G q).det := by
      simpa only [pow_two] using gram_density_square K hν z₀ q
    have h := congrArg (fun f : Complement K → ℝ => mvfderiv (𝓡 3) f p (u i)) (funext hs)
    rw [mvfderiv_fun_mul ((hρ p).mdifferentiableAt (by simp)) ((hρ p).mdifferentiableAt (by simp)),
      native_mvfderiv_det_three K G p ((hG p).mdifferentiableAt (by simp)),
      det_row_sum_right_inverse (G p) (L p) _ (hLG p)] at h
    change ρ p * mvfderiv (𝓡 3) ρ p (u i) + ρ p * mvfderiv (𝓡 3) ρ p (u i) =
      (G p).det * Matrix.trace (L p * dg i) at h
    rw [hTrace i, ← gram_density_square K hν z₀ p] at h
    have hzero : (2 * ρ p) * (mvfderiv (𝓡 3) ρ p (u i) - ρ p * Matrix.trace (Γ i)) = 0 := by
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) hρne))
  have hInv (i : Fin 3) : dl i = -(L p * Γ i) - (Γ i)ᵀ * L p := by
    have h := mvderiv_mat_mul K L G p hL hG (u i)
    have he : (fun q => L q * G q) = fun _ => (1 : Mat3) := funext hLG
    rw [he, mvfderiv_const] at h
    change (0 : Mat3) = dl i * G p + L p * dg i at h
    have hp := congrArg (fun M : Mat3 => M * L p) h
    rw [Matrix.zero_mul, Matrix.add_mul, Matrix.mul_assoc (dl i), hGL, Matrix.mul_one] at hp
    have ht : L p * dg i * L p = L p * Γ i + (Γ i)ᵀ * L p := by
      rw [hmetric, Matrix.mul_add, Matrix.add_mul]
      congr 1
      · rw [← Matrix.mul_assoc (L p) (Γ i), Matrix.mul_assoc (L p * Γ i), hGL, Matrix.mul_one]
      · rw [← Matrix.mul_assoc (L p) (G p), hLG, Matrix.one_mul]
    calc
      dl i = dl i + L p * dg i * L p - L p * dg i * L p := by abel
      _ = _ := by rw [← hp, zero_sub, ht]; abel
  have hEntry (i : Fin 3) :
      (ρ p)⁻¹ * mvfderiv (𝓡 3) (fun q => ρ q * L q i j) p (u i) =
        Matrix.trace (Γ i) * L p i j - (L p * Γ i) i j - ((Γ i)ᵀ * L p) i j := by
    have hij := ((contMDiff_pi_space.mp (contMDiff_pi_space.mp hL i) j) p).mdifferentiableAt (by simp)
    rw [mvfderiv_fun_mul ((hρ p).mdifferentiableAt (by simp)) hij]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hdensity i, mvderiv_mat_entry K L p ((hL p).mdifferentiableAt (by simp))]
    change (ρ p)⁻¹ * (ρ p * dl i i j + L p i j * (ρ p * Matrix.trace (Γ i))) = _
    rw [hInv]
    simp only [Matrix.sub_apply, Matrix.neg_apply]
    rw [show ρ p * (-(L p * Γ i) i j - ((Γ i)ᵀ * L p) i j) +
        L p i j * (ρ p * Matrix.trace (Γ i)) =
        ρ p * (Matrix.trace (Γ i) * L p i j - (L p * Γ i) i j - ((Γ i)ᵀ * L p) i j) by ring]
    rw [← mul_assoc, inv_mul_cancel₀ hρne, one_mul]
  have hCancel : (∑ i : Fin 3, Matrix.trace (Γ i) * L p i j) =
      ∑ i : Fin 3, ((Γ i)ᵀ * L p) i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    rw [hΓ i k k]
  change (ρ p)⁻¹ * ∑ i : Fin 3, mvfderiv (𝓡 3) (fun q => ρ q * L q i j) p (u i) =
    -(∑ i : Fin 3, ∑ k : Fin 3, L p i k * Γ i k j)
  rw [Finset.mul_sum]
  simp only [hEntry, Finset.sum_sub_distrib, hCancel, Matrix.mul_apply]
  ring

run_cmd recordBoundary "SPATIAL_DENSITY_CANCELLATION_CHECKED"
private theorem patchedConeInner_zero_right (K : Representative) (ν : ℝ)
    (p : Complement K) (u : TangentSpace (𝓡 3) p) :
    patchedConeInner K ν p u 0 = 0 := by
  have h := patchedConeInner_smul_right K ν (0 : ℝ) p u (0 : TangentSpace (𝓡 3) p)
  simpa only [zero_smul,zero_mul] using h
private abbrev EndCoordinates := R3 × ℝ
private abbrev CylinderCoordinates := Model 3 × ℝ

private def spatialChart (K : Representative) (z₀ : Circle) :
    OpenPartialHomeomorph UnitS3 R3 where
  toFun := rotatedChartInverse (K z₀)
  invFun := rotatedChart (K z₀)
  source := complementOpen K
  target := complementCoordinateOpen K z₀
  map_source' y hy := complementCoordinates_mem K z₀ ⟨y,hy⟩
  map_target' _ hx := hx
  left_inv' b hb := rotatedChart_right_inv (K z₀) b (complementPoint_ne_pole K z₀ ⟨b,hb⟩)
  right_inv' x _ := rotatedChart_left_inv (K z₀) x
  open_source := (complementOpen K).isOpen
  open_target := (complementCoordinateOpen K z₀).isOpen
  continuousOn_toFun b hb :=
    (rotatedChartInverse_contMDiffAt (K z₀) b (complementPoint_ne_pole K z₀ ⟨b,hb⟩)).continuousAt.continuousWithinAt
  continuousOn_invFun := (rotatedChart_contMDiff (K z₀)).continuous.continuousOn

private theorem published_end_chart_in_the_same_named_coordinates :
∀ {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z =>
    ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk);
  let EC := R3 × ℝ;
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ p, p ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (z₀ : Circle) (tm : Completion.PositiveTime), 1 < tm.val →
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := Complement Kb;
    ∀ (hp : ∀ y : B, off e (y.val,tm)) (y : B),
    let q := fun b : B => ASDGeometry.endPoint G e (b.val,tm) (hp b);
    let sp := spatialChart Kb z₀;
    let tc := Completion.positiveTimeOpen.openPartialHomeomorphSubtypeCoe ⟨tm⟩;
    let productChart := sp.prod tc;
    let productTangent (r v : EC) : Model 3 × ℝ :=
      (mfderiv 𝓘(ℝ,R3) (𝓡 3) sp.symm r.1 v.1, v.2);
    ∃ endChart : OpenPartialHomeomorph P cyl,
      endChart.source = U ∧ q y ∈ endChart.source ∧
      let A := endChart.trans productChart;
      ContMDiffOn (𝓡 4) 𝓘(ℝ,EC) ∞ A A.source ∧
      ContMDiffOn 𝓘(ℝ,EC) (𝓡 4) ∞ A.symm A.target ∧
      (∀ b : B, q b ∈ A.source ∧ A (q b) = (complementCoordinates Kb z₀ b,tm.val)) ∧
      ∃ hDom : ∀ r : EC, r ∈ A.target →
          1 < (productChart.symm r).2.val ∧ off e (productChart.symm r),
        (∀ (r : EC) (hr : r ∈ A.target),
          A.symm r = ASDGeometry.endPoint G e (productChart.symm r) (hDom r hr).2) ∧
        (∀ (r : EC) (hr : r ∈ A.target) (v : EC),
          mfderiv 𝓘(ℝ,EC) (𝓡 4) A.symm r v =
            ASDGeometry.endVector G e (productChart.symm r) (hDom r hr).2 (productTangent r v))
:= by
  exact @OriginalASDEndHasItsPureSpatialTimeProductChart.the_actual_end_slice_has_its_literal_forward_and_inverse_product_chart_reads

run_cmd recordBoundary "PUBLISHED_B1068_LITERAL_BRIDGE_CHECKED"

private def spatialLift {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool)
    (tm : Completion.PositiveTime) (b : Complement (ASDGeometry.endKnot (K := K) e))
    (hb : ASDGeometry.openEndMap (d := disk) e (b.val,tm) ∉ range (Completion.surfaceMap disk)) :
    TangentSpace (𝓡 3) b →L[ℝ] TangentSpace (𝓡 4) (ASDGeometry.endPoint G e (b.val,tm) hb) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ((ASDGeometry.inclusionDerivativeInverse G _).comp
    (mfderiv Completion.ambientEndModel (𝓡 4) (ASDGeometry.openEndMap (d := disk) e) (b.val,tm))).comp
    ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement (ASDGeometry.endKnot (K := K) e) → UnitS3) b).prod 0)



section ProductCoordinateCalculus
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]

private theorem coordinate_inverse_differentials
    (e : OpenPartialHomeomorph M EndCoordinates)
    (he : ContMDiffOn (𝓡 4) 𝓘(ℝ,EndCoordinates) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,EndCoordinates) (𝓡 4) ∞ e.symm e.target)
    (p : M) (hp : p ∈ e.source) :
    let A := mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) e p;
    let B := mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) e.symm (e p);
    A ∘L B = ContinuousLinearMap.id ℝ EndCoordinates ∧
    B ∘L A = ContinuousLinearMap.id ℝ (Model 4) := by
  have hx := e.map_source hp
  have hA := ((he p hp).contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hB := ((hi (e p) hx).contMDiffAt (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hL : (e.symm ∘ e : M → M) =ᶠ[𝓝 p] id := by
    have hn : ∀ᶠ y in 𝓝 p, y ∈ e.source := e.open_source.mem_nhds hp
    exact hn.mono fun _ hy => e.left_inv hy
  have hR : (e ∘ e.symm : EndCoordinates → EndCoordinates) =ᶠ[𝓝 (e p)] id := by
    have hn : ∀ᶠ y in 𝓝 (e p), y ∈ e.target := e.open_target.mem_nhds hx
    exact hn.mono fun _ hy => e.right_inv hy
  have hleft := hL.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [mfderiv_comp p hB hA, mfderiv_id] at hleft
  have hright := hR.mfderiv_eq (I := 𝓘(ℝ,EndCoordinates)) (I' := 𝓘(ℝ,EndCoordinates))
  have hA' : MDifferentiableAt (𝓡 4) 𝓘(ℝ,EndCoordinates) e (e.symm (e p)) := by
    rw [e.left_inv hp]
    exact hA
  rw [mfderiv_comp (e p) hA' hB, e.left_inv hp, mfderiv_id] at hright
  exact ⟨hright, hleft⟩

private theorem smooth_constant_coordinate_section (v : EndCoordinates) :
    ContMDiff 𝓘(ℝ,EndCoordinates) 𝓘(ℝ,EndCoordinates).tangent ∞
      (fun x => (⟨x,v⟩ : TangentBundle 𝓘(ℝ,EndCoordinates) EndCoordinates)) := by
  have hp : ContMDiff 𝓘(ℝ,EndCoordinates) 𝓘(ℝ,EndCoordinates × EndCoordinates) ∞
      (fun x : EndCoordinates => (x,v)) := (contDiff_id.prodMk contDiff_const).contMDiff
  have h : ContMDiff (𝓘(ℝ,EndCoordinates).prod 𝓘(ℝ,EndCoordinates))
      𝓘(ℝ,EndCoordinates).tangent ∞
      (fun y : ModelProd EndCoordinates EndCoordinates =>
        (⟨y.1,y.2⟩ : TangentBundle 𝓘(ℝ,EndCoordinates) EndCoordinates)) :=
    (tangentBundleModelSpaceDiffeomorph (I := 𝓘(ℝ,EndCoordinates)) (⊤ : ℕ∞)).symm.contMDiff
  rw [← modelWithCornersSelf_prod] at h
  exact h.comp hp

private theorem pullback_constant_coordinates_commute [IsManifold (𝓡 4) ∞ M]
    (e : M → EndCoordinates) (p : M)
    (he : ContMDiffAt (𝓡 4) 𝓘(ℝ,EndCoordinates) ∞ e p) (v w : EndCoordinates) :
    _root_.VectorField.mlieBracket (𝓡 4)
      (_root_.VectorField.mpullback (𝓡 4) 𝓘(ℝ,EndCoordinates) e (fun _ => v))
      (_root_.VectorField.mpullback (𝓡 4) 𝓘(ℝ,EndCoordinates) e (fun _ => w)) p = 0 := by
  have hBracket : _root_.VectorField.mlieBracket 𝓘(ℝ,EndCoordinates)
      (fun _ : EndCoordinates => v) (fun _ : EndCoordinates => w) = 0 := by
    rw [← _root_.VectorField.mlieBracketWithin_univ, _root_.VectorField.mlieBracketWithin_eq_lieBracketWithin]
    funext x
    simp [_root_.VectorField.lieBracket]
  let : IsManifold (𝓡 4) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [← _root_.VectorField.mpullback_mlieBracket
    ((smooth_constant_coordinate_section v) (e p) |>.mdifferentiableAt (by simp))
    ((smooth_constant_coordinate_section w) (e p) |>.mdifferentiableAt (by simp)) he (by simp),
    hBracket]
  simp [_root_.VectorField.mpullback]

private theorem scalar_germ_mvfderiv (p : M) {f h : M → ℝ} (he : f =ᶠ[𝓝 p] h) :
    mvfderiv (𝓡 4) f p = mvfderiv (𝓡 4) h p := by
  ext v
  exact DFunLike.congr_fun (he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))) v

end ProductCoordinateCalculus

section
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
private theorem metric_time_direction_derivative_zero
    (ψ : EndCoordinates → M) (x : EndCoordinates) (m : M → ℝ)
    (hψ : MDifferentiableAt 𝓘(ℝ,EndCoordinates) (𝓡 4) ψ x)
    (hline : (fun t : ℝ => m (ψ (x.1,x.2+t))) =ᶠ[𝓝 0] fun _ => m (ψ x)) :
    mvfderiv (𝓡 4) m (ψ x) (mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) ψ x (0,1)) = 0 := by
  by_cases hd : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) m (ψ x)
  · rw [← mvfderiv_comp_apply x hd hψ, mvfderiv_eq_fderiv]
    let line (t : ℝ) : EndCoordinates := (x.1,x.2+t)
    have hL : HasDerivAt line (0,1) 0 :=
      (hasDerivAt_const 0 x.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add x.2)
    have hL0 : line 0 = x := by simp [line]
    have hCm : HasFDerivAt (m ∘ ψ) (fderiv ℝ (m ∘ ψ) x) (line 0) := by
      rw [hL0]
      exact (hd.comp x hψ).differentiableAt.hasFDerivAt
    have hD := (hCm.comp 0 hL.hasFDerivAt).hasDerivAt
    have hEq : deriv (fun t : ℝ => m (ψ (x.1,x.2+t))) 0 = fderiv ℝ (m ∘ ψ) x (0,1) := by
      simpa [line,Function.comp_def,ContinuousLinearMap.comp_apply] using hD.deriv
    have hZero := hline.deriv_eq
    rw [deriv_const] at hZero
    exact hEq.symm.trans hZero
  · have hz := mfderiv_zero_of_not_mdifferentiableAt hd
    rw [mvfderiv, hz]
    simp

end

private theorem boundaryInclusion_invertible (B : Representative)
    (p : KnotHolonomy.Family.KnotComplement.Complement B) :
    (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : KnotHolonomy.Family.KnotComplement.Complement B → UnitS3) p).IsInvertible := by
  classical
  let U := complementOpen B
  let inc : U → UnitS3 := Subtype.val
  let q : U := p
  let lift : UnitS3 → U := fun y => if hy : y ∈ U then ⟨y,hy⟩ else q
  have hNear : inc ∘ lift =ᶠ[𝓝 q.val] id := by
    filter_upwards [U.isOpen.mem_nhds q.property] with y hy
    change inc (if hy' : y ∈ U then ⟨y,hy'⟩ else q) = y
    have hyU : y ∈ U := hy
    rw [dite_eq_left hyU]
  have hL : ContMDiffAt (𝓡 3) (𝓡 3) ∞ lift q.val :=
    (ContMDiffAt.subtypeVal_comp_iff U lift q.val).mp
      (contMDiffAt_id.congr_of_eventuallyEq hNear)
  have hInc : MDifferentiableAt (𝓡 3) (𝓡 3) inc q :=
    ((contMDiff_subtype_val (I := 𝓡 3) (U := U)).contMDiffAt (x := q) :
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ inc q).mdifferentiableAt (by simp)
  have hLeft : lift ∘ inc = id := by
    funext y
    change (if hy : y.val ∈ U then ⟨y.val,hy⟩ else q) = y
    have hy : y.val ∈ U := y.property
    rw [dite_eq_left hy]
  have hComp := mfderiv_comp q (hL.mdifferentiableAt (by simp)) hInc
  rw [hLeft, mfderiv_id] at hComp
  have hInjective : Function.Injective (mfderiv (𝓡 3) (𝓡 3) inc q) := by
    intro v w heq
    have hv := congrArg (fun L => L v) hComp
    have hw := congrArg (fun L => L w) hComp
    change v = mfderiv (𝓡 3) (𝓡 3) lift q.val (mfderiv (𝓡 3) (𝓡 3) inc q v) at hv
    change w = mfderiv (𝓡 3) (𝓡 3) lift q.val (mfderiv (𝓡 3) (𝓡 3) inc q w) at hw
    exact hv.trans ((congrArg (fun t : Model 3 => mfderiv (𝓡 3) (𝓡 3) lift q.val t) heq).trans hw.symm)
  exact ⟨(LinearMap.linearEquivOfInjective (mfderiv (𝓡 3) (𝓡 3) inc q).toLinearMap
    hInjective rfl).toContinuousLinearEquiv, rfl⟩



private theorem spatialLift_spatial_read {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (e : Bool)
    (tm : Completion.PositiveTime) (b : Complement (ASDGeometry.endKnot (K := K) e))
    (hb : ASDGeometry.openEndMap (d := disk) e (b.val,tm) ∉ range (Completion.surfaceMap disk))
    (w : TangentSpace (𝓡 3) b) :
    ASDGeometry.endSpatialVector G e (b.val,tm) hb
      ((mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement (ASDGeometry.endKnot (K := K) e) → UnitS3) b) w, 0) = w :=
  (boundaryInclusion_invertible _ b).inverse_apply_eq.mpr rfl


private theorem cone_divergence_from_actual_spatial_connection
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Representative) {ν : ℝ} (hν : ν ≠ 0) (z₀ : Circle)
    (cov : CovariantDerivative (𝓡 3) F (Bundle.Trivial (Complement K) F))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (α : ConeSmoothOneForm K F) (p : Complement K) (Γ : Fin 3 → Mat3)
    (hΓ : ∀ i k j, Γ i k j = Γ k i j)
    (hMetric : ∀ i,
      Matrix.of (mvfderiv (𝓡 3) (patchedConeCoordinateGram K ν z₀) p (bframe K z₀ p i)) =
        Γ i * patchedConeCoordinateGram K ν z₀ p + patchedConeCoordinateGram K ν z₀ p * (Γ i)ᵀ) :
    coneSmoothCoordinateDivergence K hν z₀ cov hcov α p =
      ∑ i : Fin 3, ∑ j : Fin 3, raisedEntries K ν z₀ p i j •
        (cov (fun q => α q (bframe K z₀ q j)) p (bframe K z₀ p i) -
          ∑ k : Fin 3, Γ i j k • α p (bframe K z₀ p k)) := by
  let ρ := nativeConeCoordinateDensity K ν z₀
  let L := raisedEntries K ν z₀
  let u := bframe K z₀ p
  let a (j : Fin 3) (q : Complement K) := α q (bframe K z₀ q j)
  let β (i j : Fin 3) (q : Complement K) := ρ q * L q i j
  let term (i j : Fin 3) (q : Complement K) := β i j q • a j q
  let D (i j : Fin 3) := mvfderiv (𝓡 3) (β i j) p (u i)
  let b (j : Fin 3) := ∑ i : Fin 3, L p i j • u i
  have hρ := nativeConeCoordinateDensity_contMDiff K hν z₀
  have hL := raisedEntries_smooth K hν z₀
  have hρne : ρ p ≠ 0 := (nativeConeCoordinateDensity_pos K hν z₀ p).ne'
  have ha (j : Fin 3) := coneOneFormApplied_contMDiffAt K α
    (fun q => bframe K z₀ q j) p (complementCoordinateFrame_contMDiff K z₀ (Pi.single j 1) p)
  have hβ (i j : Fin 3) : ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ (β i j) p :=
    (hρ p).mul (contMDiff_pi_space.mp (contMDiff_pi_space.mp hL i) j p)
  have ht (i j : Fin 3) : ContMDiffAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ,F)) ∞
      (fun q => (⟨q,term i j q⟩ : TotalSpace F (Bundle.Trivial (Complement K) F))) p :=
    (hβ i j).smul_section (ha j)
  have hA (i : Fin 3) : (fun q => ρ q • α q (nativeConeRaisedCoordinate K ν z₀ q i)) =
      fun q => ∑ j : Fin 3, term i j q := by
    funext q
    rw [← nativeCoordinateFrame_expansion K z₀ q (nativeConeRaisedCoordinate K ν z₀ q i),
      map_sum, Finset.smul_sum]
    simp only [map_smul, smul_smul]
    rfl
  have hRow (i : Fin 3) :
      cov (fun q => ρ q • α q (nativeConeRaisedCoordinate K ν z₀ q i)) p (u i) =
        ∑ j : Fin 3, ((ρ p * L p i j) • cov (a j) p (u i) + D i j • a j p) := by
    rw [hA, coneCovariant_sum_three K cov (term i) p (ht i)]
    apply Finset.sum_congr rfl
    intro j _
    exact coneCovariant_smul_apply K cov (β i j) (a j) p
      ((hβ i j).mdifferentiableAt (by simp)) ((ha j).mdifferentiableAt (by simp)) (u i)
  have hC (j : Fin 3) :
      (ρ p)⁻¹ * ∑ i : Fin 3, D i j = -(∑ i : Fin 3, ∑ k : Fin 3, L p i k * Γ i k j) :=
    density_row_derivative K hν z₀ p Γ hΓ hMetric j
  rw [coneSmoothCoordinateDivergence_apply]
  change (ρ p)⁻¹ • (∑ i : Fin 3,
    cov (fun q => ρ q • α q (nativeConeRaisedCoordinate K ν z₀ q i)) p (u i)) = _
  simp only [hRow]
  have hTerm := coneFrameDivergence_sum (ρ p) hρne (fun j i => L p i j) (fun j i => D i j)
    (fun j => a j p) (fun j => (cov (a j) p).toLinearMap) u b (fun _ => rfl)
  change (ρ p)⁻¹ • (∑ i : Fin 3, ∑ j : Fin 3,
    ((ρ p * L p i j) • cov (a j) p (u i) + D i j • a j p)) =
    (∑ j : Fin 3, cov (a j) p (b j)) + ∑ j : Fin 3, ((ρ p)⁻¹ * ∑ i : Fin 3, D i j) • a j p at hTerm
  rw [hTerm]
  simp only [b,map_sum,map_smul,hC,neg_smul,Finset.sum_neg_distrib,← sub_eq_add_neg]
  change (∑ j : Fin 3, ∑ i : Fin 3, L p i j • cov (a j) p (u i)) -
    (∑ j : Fin 3, (∑ i : Fin 3, ∑ k : Fin 3, L p i k * Γ i k j) • a j p) =
      ∑ i : Fin 3, ∑ j : Fin 3, L p i j •
        (cov (a j) p (u i) - ∑ k : Fin 3, Γ i j k • a k p)
  rw [Finset.sum_comm (f := fun j i => L p i j • cov (a j) p (u i))]
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  simp only [Fin.sum_univ_three]
  first | module

run_cmd recordBoundary "ACTUAL_BOUNDARY_DIVERGENCE_CHECKED"
private theorem tensor2_apply_left {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (H : E [×2]→L[ℝ] F) (a b : E) :
    H.toContinuousLinearMap ![0,b] 0 a = H ![a,b] := by
  change H (Function.update ![0,b] 0 a) = _
  congr 1
  funext i
  fin_cases i <;> simp

private theorem tensor2_apply_right {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (H : E [×2]→L[ℝ] F) (a b : E) :
    H.toContinuousLinearMap ![a,0] 1 b = H ![a,b] := by
  change H (Function.update ![a,0] 1 b) = _
  congr 1
  funext i
  fin_cases i <;> simp

private theorem spatial_trace_in_raised_coordinates
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (K : Representative) {ν : ℝ} (hν : ν ≠ 0) (z₀ : Circle) (y : Complement K)
    (lift : TangentSpace (𝓡 3) y →L[ℝ] E) (H : E [×2]→L[ℝ] F) :
    (∑ j : Fin 3, H ![lift (patchedConeFrame K ν z₀ y j),lift (patchedConeFrame K ν z₀ y j)]) =
      ∑ i : Fin 3, ∑ j : Fin 3, raisedEntries K ν z₀ y i j •
        H ![lift (bframe K z₀ y i),lift (bframe K z₀ y j)] := by
  let E' := bframe K z₀ y
  let F' := patchedConeFrame K ν z₀ y
  let C (j i : Fin 3) := nativeCoordinateCovector K z₀ y i (F' j)
  let R := nativeConeRaisedCoordinate K ν z₀ y
  calc
    _ = ∑ j : Fin 3, ∑ i : Fin 3, C j i • H ![lift (E' i),lift (F' j)] := by
      apply Finset.sum_congr rfl
      intro j _
      let L := (H.toContinuousLinearMap ![0,lift (F' j)] 0).comp lift
      have h := congrArg L (nativeCoordinateFrame_expansion K z₀ y (F' j))
      change (H.toContinuousLinearMap ![0,lift (F' j)] 0)
        (lift (∑ i : Fin 3, C j i • E' i)) =
          (H.toContinuousLinearMap ![0,lift (F' j)] 0) (lift (F' j)) at h
      simp only [map_sum,map_smul,tensor2_apply_left] at h
      exact h.symm
    _ = ∑ i : Fin 3, H ![lift (E' i),lift (R i)] := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      let L := (H.toContinuousLinearMap ![lift (E' i),0] 1).comp lift
      have h := congrArg L (nativeConeRaisedCoordinate_eq_frameSum K hν z₀ y i)
      change (H.toContinuousLinearMap ![lift (E' i),0] 1) (lift (R i)) =
        (H.toContinuousLinearMap ![lift (E' i),0] 1) (lift (∑ j : Fin 3, C j i • F' j)) at h
      simp only [map_sum,map_smul,tensor2_apply_right] at h
      exact h.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      let L := (H.toContinuousLinearMap ![lift (E' i),0] 1).comp lift
      have h := congrArg L (nativeCoordinateFrame_expansion K z₀ y (R i))
      change (H.toContinuousLinearMap ![lift (E' i),0] 1)
        (lift (∑ j : Fin 3, raisedEntries K ν z₀ y i j • E' j)) =
          (H.toContinuousLinearMap ![lift (E' i),0] 1) (lift (R i)) at h
      simp only [map_sum,map_smul,tensor2_apply_right] at h
      exact h.symm

run_cmd recordBoundary "ACTUAL_PRODUCT_TRACE_CHECKED"
private theorem apply_linear_to_double_sum
    {F G : Type*} [AddCommMonoid F] [Module ℝ F] [AddCommMonoid G] [Module ℝ G]
    (L : F →ₗ[ℝ] G) (coeff : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → Fin 3 → F) (z : Fin 3 → Fin 3 → G)
    (h : ∀ i j, L (x i j) = z i j) :
    L (∑ i : Fin 3, ∑ j : Fin 3, coeff i j • x i j) =
      ∑ i : Fin 3, ∑ j : Fin 3, coeff i j • z i j := by
  simp only [map_sum, map_smul, h]

private theorem substitute_weighted_read {F : Type*} [AddCommGroup F] [Module ℝ F]
    (weighted unweighted spatial temporal first value sliceValue : F) (k : ℝ)
    (hWeighted : weighted = unweighted - (2 * k) • first - k ^ 2 • value)
    (hUnweighted : unweighted = spatial - temporal) (hValue : value = sliceValue) :
    weighted = spatial - temporal - (2 * k) • first - k ^ 2 • sliceValue := by
  rw [hWeighted, hUnweighted, hValue]

private def recordCheckedBoundary (decl : String) (stage : String) :
    Lean.Elab.Command.CommandElabM Unit := do
  let infos : Array Lean.ConstantInfo := (← Lean.getEnv).toKernelEnv.constants.foldStage2
    (fun acc _ info => acc.push info) #[]
  let some ci := infos.find? (fun ci => ci.name.toString.endsWith ("." ++ decl))
    | throwError "Missing checked declaration {decl}"
  if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any Lean.Expr.hasSorry then
    throwError "Unfinished checked declaration {decl}"
  liftM <| recordBoundary stage

private structure SpatialConnectionData {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P]
    (Kb : Representative) (ν : ℝ) (z₀ : Circle) (y : Complement Kb)
    (Q : Complement Kb → P)
    (lift : ∀ b : Complement Kb, TangentSpace (𝓡 3) b →L[ℝ] TangentSpace (𝓡 4) (Q b))
    (g : SmoothMetric (n := 4) P) where
  fields : Fin 3 → CovariantSobolev.VectorField (n := 4) (M := P)
  coefficients : Fin 3 → Mat3
  smooth : ∀ j, ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p,fields j p⟩ : TangentBundle (𝓡 4) P))
  liftGerm : ∀ᶠ b in 𝓝 y, ∀ j, fields j (Q b) = lift b (bframe Kb z₀ b j)
  connection : ∀ i j, CovariantSobolev.leviCivitaFormula g (fields j) (fields i) (Q y) =
    ∑ k : Fin 3, coefficients i j k • fields k (Q y)
  symmetric : ∀ i j k, coefficients i j k = coefficients j i k
  metricCompatibility : ∀ i,
    Matrix.of (mvfderiv (𝓡 3) (patchedConeCoordinateGram Kb ν z₀) y (bframe Kb z₀ y i)) =
      coefficients i * patchedConeCoordinateGram Kb ν z₀ y +
        patchedConeCoordinateGram Kb ν z₀ y * (coefficients i)ᵀ

private structure SpatialEndChartData {P : Type*} [TopologicalSpace P] [ChartedSpace (Model 4) P]
    [IsManifold (𝓡 4) ∞ P]
    (Kb : Representative) (ν : ℝ) (z₀ : Circle) (y : Complement Kb)
    (slice : Complement Kb → P)
    (lift : ∀ b : Complement Kb, TangentSpace (𝓡 3) b →L[ℝ] TangentSpace (𝓡 4) (slice b))
    (g : SmoothMetric (n := 4) P) where
  chart : OpenPartialHomeomorph P EndCoordinates
  X : EndCoordinates → CovariantSobolev.VectorField (n := 4) (M := P)
  centreIn : slice y ∈ chart.source
  chartSmooth : ContMDiffOn (𝓡 4) 𝓘(ℝ,EndCoordinates) ∞ chart chart.source
  inverseSmooth : ContMDiffOn 𝓘(ℝ,EndCoordinates) (𝓡 4) ∞ chart.symm chart.target
  fieldInverse : ∀ (p : P), p ∈ chart.source → ∀ v,
    X v p = mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) chart.symm (chart p) v
  fieldSmooth : ∀ v, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
    (fun p => (⟨p,X v p⟩ : TangentBundle (𝓡 4) P)) chart.source
  sliceSmooth : ∀ b, ContMDiffAt (𝓡 3) (𝓡 4) ∞ slice b
  sliceDerivative : ∀ b i, mfderiv (𝓡 3) (𝓡 4) slice b (bframe Kb z₀ b i) =
    X (Pi.single i 1, 0) (slice b)
  liftValue : ∀ b i, X (Pi.single i 1,0) (slice b) = lift b (bframe Kb z₀ b i)
  spatialPairing : ∀ b j k,
    g.tensor (slice b) (X (Pi.single j 1,0) (slice b)) (X (Pi.single k 1,0) (slice b)) =
      patchedConeCoordinateGram Kb ν z₀ b j k
  timePairing : ∀ (p : P), p ∈ chart.source → ∀ v, g.tensor p (X v p) (X (0,1) p) = v.2
  commute : ∀ v w, _root_.VectorField.mlieBracket (𝓡 4) (X v) (X w) (slice y) = 0
  spaceTimeDerivative : ∀ i j : Fin 3,
    mvfderiv (𝓡 4) (fun p => g.tensor p (X (Pi.single i 1,0) p) (X (Pi.single j 1,0) p))
      (slice y) (X (0,1) (slice y)) = 0

run_cmd recordBoundary "ACTUAL_PRODUCT_FIELDS_FROM_READS_TYPE_BEGIN"

set_option linter.unusedTactic false in
/- A proof's asynchronous info tree can arrive after the tactic-coverage lint. -/
set_option linter.unreachableTactic false in
set_option Elab.async true in
private theorem actual_product_fields_from_chart_reads {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (ν : ℕ) (D : ASDGeometry.MetricData G)
    (_hProduct : ASDGeometry.ProductEndNormalForm G ν D) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let _cyl := UnitS3 × Completion.PositiveTime;
    let off := fun e z =>
      ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk);
    let g := D.metric;
    ∀ (e : Bool) (z₀ : Circle) (tm : Completion.PositiveTime),
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := Complement Kb;
    ∀ (hp : ∀ y : B, off e (y.val,tm)) (y : B),
    let q := fun b : B => ASDGeometry.endPoint G e (b.val,tm) (hp b);
    let sp := spatialChart Kb z₀;
    let tc := Completion.positiveTimeOpen.openPartialHomeomorphSubtypeCoe ⟨tm⟩;
    let productChart := sp.prod tc;
    let productTangent (r v : EndCoordinates) : CylinderCoordinates :=
      (mfderiv 𝓘(ℝ,R3) (𝓡 3) sp.symm r.1 v.1, v.2);
    ∀ A : OpenPartialHomeomorph P EndCoordinates,
    (∀ r : EndCoordinates, r ∈ A.target → r ∈ productChart.target) →
    ContMDiffOn (𝓡 4) 𝓘(ℝ,EndCoordinates) ∞ A A.source →
    ContMDiffOn 𝓘(ℝ,EndCoordinates) (𝓡 4) ∞ A.symm A.target →
    (∀ b : B, q b ∈ A.source ∧ A (q b) = (complementCoordinates Kb z₀ b,tm.val)) →
    ∀ (hDom : ∀ r : EndCoordinates, r ∈ A.target →
        1 < (productChart.symm r).2.val ∧
          ASDGeometry.openEndMap (d := disk) e (productChart.symm r) ∉ range (Completion.surfaceMap disk)),
    (∀ (r : EndCoordinates) (hr : r ∈ A.target),
        A.symm r = ASDGeometry.endPoint G e (productChart.symm r) (hDom r hr).2) →
    (∀ (r : EndCoordinates) (hr : r ∈ A.target) (v : EndCoordinates),
        mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) A.symm r v =
          ASDGeometry.endVector G e (productChart.symm r) (hDom r hr).2 (productTangent r v)) →
    Nonempty (SpatialEndChartData Kb (ν : ℝ) z₀ y q (fun b => spatialLift G e tm b (hp b)) g)  := by
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro cyl off g e z₀ tm Kb B hp y q sp tc productChart productTangent A targetInProduct
    hA hAi hPublishedSlice hDom hSymmRead hAinvVal
  let slice := q
  let centre := slice y
  have hqA : centre ∈ A.source := (hPublishedSlice y).1
  have hsp' : ContMDiffOn 𝓘(ℝ,R3) (𝓡 3) ∞ sp.symm sp.target :=
    (rotatedChart_contMDiff (Kb z₀)).contMDiffOn
  let X (v : EndCoordinates) := _root_.VectorField.mpullback (𝓡 4) 𝓘(ℝ,EndCoordinates) A (fun _ => v)
  have hXInvLiteral (p : P) (hp : p ∈ A.source) (v : EndCoordinates) :
      _root_.VectorField.mpullback (𝓡 4) 𝓘(ℝ,EndCoordinates) A (fun _ => v) p =
        (mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) A.symm (A p)) v := by
    as_aux_lemma =>
      have h := coordinate_inverse_differentials A hA hAi p hp
      change ((mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) A p).inverse) v = _
      rw [ContinuousLinearMap.inverse_eq h.1 h.2]
      rfl
  have hXInv (p : P) (hp : p ∈ A.source) (v : EndCoordinates) :
      X v p = (mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) A.symm (A p)) v := hXInvLiteral p hp v
  have hXSLiteral (v : EndCoordinates) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,_root_.VectorField.mpullback (𝓡 4) 𝓘(ℝ,EndCoordinates) A (fun _ => v) p⟩ :
        TangentBundle (𝓡 4) P)) A.source := by
    as_aux_lemma =>
      intro p hp
      have h := coordinate_inverse_differentials A hA hAi p hp
      have hi := ContinuousLinearMap.IsInvertible.of_inverse h.1 h.2
      exact (((smooth_constant_coordinate_section v) (A p)).mpullback_vectorField_preimage
        ((hA p hp).contMDiffAt (A.open_source.mem_nhds hp)) hi (by simp)).contMDiffWithinAt
  have hXS (v : EndCoordinates) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,X v p⟩ : TangentBundle (𝓡 4) P)) A.source := hXSLiteral v
  run_tac do liftM <| recordBoundary "ACTUAL_PRODUCT_PULLBACK_FIELDS_READY"
  let timeField := X (0,1)
  have hXP (y : EndCoordinates) (hy : y ∈ A.target) (v : EndCoordinates) :
      X v (A.symm y) =
        ASDGeometry.endVector G e (productChart.symm y) (hDom y hy).2 (productTangent y v) := by
    rw [hXInv _ (A.map_target hy), A.right_inv hy]
    exact hAinvVal y hy v
  run_tac do liftM <| recordBoundary "ACTUAL_PRODUCT_PULLBACK_INVERSE_READY"
  have hLiftTime (y : EndCoordinates) : productTangent y (0,1) = (0,1) := by
    simp [productTangent]


  let bOf (r : EndCoordinates) (hr : r ∈ A.target) : B :=
    ASDGeometry.endBoundaryPoint G e (productChart.symm r) (hDom r hr).2
  have hbCoord (r : EndCoordinates) (hr : r ∈ A.target) :
      complementCoordinates Kb z₀ (bOf r hr) = r.1 := sp.right_inv (targetInProduct r hr).1
  let inc : B → UnitS3 := Subtype.val
  have hInc : ContMDiff (𝓡 3) (𝓡 3) ∞ inc :=
    contMDiff_subtype_val (I := 𝓡 3) (U := complementOpen Kb)
  have hCoord := complementCoordinates_contMDiff Kb z₀
  have hSpRead : sp.symm ∘ complementCoordinates Kb z₀ = inc := by
    funext b
    exact sp.left_inv b.property
  run_tac do liftM <| recordBoundary "ACTUAL_PRODUCT_BOUNDARY_COORDINATES_READY"
  have hLiftSpatial (r : EndCoordinates) (hr : r ∈ A.target) (components : EndCoordinates) :
      ASDGeometry.endSpatialVector G e (productChart.symm r) (hDom r hr).2 (productTangent r components) =
        complementCoordinateFrame Kb z₀ (bOf r hr) components.1 := by
    as_aux_lemma =>
      let b := bOf r hr
      have hm : MDifferentiableAt 𝓘(ℝ,R3) (𝓡 3) sp.symm (complementCoordinates Kb z₀ b) := by
        rw [hbCoord r hr]
        exact ((hsp' r.1 (targetInProduct r hr).1).contMDiffAt (sp.open_target.mem_nhds (targetInProduct r hr).1)).mdifferentiableAt (by simp)
      have hD := mfderiv_comp b hm ((hCoord b).mdifferentiableAt (by simp))
      rw [hSpRead] at hD
      have hp := DFunLike.congr_fun hD (complementCoordinateFrame Kb z₀ b components.1)
      change mfderiv (𝓡 3) (𝓡 3) inc b (complementCoordinateFrame Kb z₀ b components.1) =
        mfderiv 𝓘(ℝ,R3) (𝓡 3) sp.symm (complementCoordinates Kb z₀ b)
          (mfderiv (𝓡 3) 𝓘(ℝ,R3) (complementCoordinates Kb z₀) b
            (complementCoordinateFrame Kb z₀ b components.1)) at hp
      have hline : mfderiv (𝓡 3) 𝓘(ℝ,R3) (complementCoordinates Kb z₀) b
          (complementCoordinateFrame Kb z₀ b components.1) = components.1 :=
        complementCoordinateFrame_velocity Kb z₀ b components.1
      rw [hline] at hp
      have hread := congrArg (fun x : R3 =>
        (mfderiv 𝓘(ℝ,R3) (𝓡 3) sp.symm x components.1 : Model 3)) (hbCoord r hr)
      exact (boundaryInclusion_invertible Kb b).inverse_apply_eq.mpr (hp.trans hread).symm
  run_tac do liftM <| recordBoundary "ACTUAL_PRODUCT_SPATIAL_VECTOR_READ_READY"
  have hPair (r : EndCoordinates) (hr : r ∈ A.target) (components b : EndCoordinates) :
      g.tensor (A.symm r) (X components (A.symm r)) (X b (A.symm r)) = components.2*b.2 +
        patchedConeInner Kb (ν : ℝ) (bOf r hr) (complementCoordinateFrame Kb z₀ (bOf r hr) components.1)
          (complementCoordinateFrame Kb z₀ (bOf r hr) b.1) := by
    as_aux_lemma =>
      have h := _hProduct e (productChart.symm r) (hDom r hr).1 (hDom r hr).2 (productTangent r components) (productTangent r b)
      rw [hLiftSpatial r hr components, hLiftSpatial r hr b] at h
      have ha := hXP r hr components
      have hb := hXP r hr b
      rw [hSymmRead r hr] at ha hb ⊢
      rw [ha,hb]
      exact h
  run_tac do liftM <| recordBoundary "ACTUAL_PRODUCT_FULL_METRIC_PAIR_READY"
  have hTimePair (p : P) (hpA : p ∈ A.source) (components : EndCoordinates) :
      g.tensor p (X components p) (timeField p) = components.2 := by
    as_aux_lemma =>
      have h := hPair (A p) (A.map_source hpA) components (0,1)
      rw [A.left_inv hpA] at h
      change g.tensor p (X components p) (timeField p) = _ at h
      change g.tensor p (X components p) (timeField p) =
        components.2 * 1 + patchedConeInner Kb (ν : ℝ) _ (complementCoordinateFrame Kb z₀ _ components.1)
          (complementCoordinateFrame Kb z₀ _ 0) at h
      simpa only [map_zero,patchedConeInner_zero_right,mul_one,add_zero] using h
  run_tac do liftM <| recordBoundary "ACTUAL_PRODUCT_METRIC_PAIRINGS_READY"
  let coordinateDirection (i : Fin 3) : EndCoordinates := (Pi.single i 1,0)
  let coordinate (b : B) : EndCoordinates := (complementCoordinates Kb z₀ b,tm.val)
  have hReadQ (b : B) : slice b ∈ A.source ∧ A (slice b) = coordinate b :=
    hPublishedSlice b
  have hCoordA (b : B) : coordinate b ∈ A.target := (hReadQ b).2 ▸ A.map_source (hReadQ b).1
  have hQleft (b : B) : A.symm (coordinate b) = slice b := by rw [← (hReadQ b).2, A.left_inv (hReadQ b).1]
  have hQcomposition : slice = A.symm ∘ coordinate := funext fun b => (hQleft b).symm
  have hCoordinateSmooth : ContMDiff (𝓡 3) 𝓘(ℝ,EndCoordinates) ∞ coordinate := by
    rw [show 𝓘(ℝ,EndCoordinates) = 𝓘(ℝ,R3).prod 𝓘(ℝ,ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hCoord.prodMk contMDiff_const
  have hQat (b : B) : ContMDiffAt (𝓡 3) (𝓡 4) ∞ slice b := by
    rw [hQcomposition]
    exact ((hAi (coordinate b) (hCoordA b)).contMDiffAt (A.open_target.mem_nhds (hCoordA b))).comp b
      (hCoordinateSmooth b)
  have hQdiff (b : B) (i : Fin 3) : mfderiv (𝓡 3) (𝓡 4) slice b (bframe Kb z₀ b i) =
      X (coordinateDirection i) (slice b) := by
    as_aux_lemma =>
      have hv : mfderiv (𝓡 3) 𝓘(ℝ,EndCoordinates) coordinate b (bframe Kb z₀ b i) = coordinateDirection i := by
        rw [show 𝓘(ℝ,EndCoordinates) = 𝓘(ℝ,R3).prod 𝓘(ℝ,ℝ) from modelWithCornersSelf_prod,
          ← chartedSpaceSelf_prod]
        change mfderiv (𝓡 3) (𝓘(ℝ,R3).prod 𝓘(ℝ,ℝ))
          (fun b' : B => (complementCoordinates Kb z₀ b',tm.val)) b (bframe Kb z₀ b i) = _
        rw [mfderiv_prodMk ((hCoord b).mdifferentiableAt (by simp)) mdifferentiableAt_const, mfderiv_const]
        exact Prod.ext (complementCoordinateFrame_velocity Kb z₀ b (Pi.single i 1)) rfl
      have hinv := ((hAi (coordinate b) (hCoordA b)).contMDiffAt (A.open_target.mem_nhds (hCoordA b))).mdifferentiableAt (by simp)
      have h := DFunLike.congr_fun (mfderiv_comp b hinv ((hCoordinateSmooth b).mdifferentiableAt (by simp))) (bframe Kb z₀ b i)
      change mfderiv (𝓡 3) (𝓡 4) (A.symm ∘ coordinate) b (bframe Kb z₀ b i) =
        mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) A.symm (coordinate b)
          (mfderiv (𝓡 3) 𝓘(ℝ,EndCoordinates) coordinate b (bframe Kb z₀ b i)) at h
      rw [← hQcomposition,hv] at h
      rw [hXInv _ (hReadQ b).1, (hReadQ b).2]
      exact h
  have hLiftQ (b : B) (i : Fin 3) :
      X ((Pi.single i 1,0) : EndCoordinates) (slice b) = spatialLift G e tm b (hp b) (bframe Kb z₀ b i) := by
    as_aux_lemma =>
      let r := coordinate b
      have hr := hCoordA b
      have hCB : (b.val,tm) ∈ productChart.source := ⟨b.property,mem_univ _⟩
      have hc : productChart.symm r = (b.val,tm) := by
        have hx := productChart.left_inv hCB
        have hr' : productChart (b.val,tm) = r := rfl
        rw [hr'] at hx
        exact hx
      have hb : bOf r hr = b := Subtype.ext (congrArg Prod.fst hc)
      have hvel (components : EndCoordinates) : productTangent r components =
          (mfderiv (𝓡 3) (𝓡 3) inc b (complementCoordinateFrame Kb z₀ b components.1), components.2) := by
        have h := hLiftSpatial r hr components
        have hinv := (boundaryInclusion_invertible Kb (bOf r hr)).inverse_apply_eq.mp h
        change (productTangent r components).1 = mfderiv (𝓡 3) (𝓡 3) inc (bOf r hr)
          (complementCoordinateFrame Kb z₀ (bOf r hr) components.1) at hinv
        rw [hb] at hinv
        exact Prod.ext hinv rfl
      have hSub : (⟨productChart.symm r, (hDom r hr).2⟩ : {p : cyl // off e p}) = ⟨(b.val,tm),hp b⟩ :=
        Subtype.ext hc
      have hNative := congrArg (fun p : {p : cyl // off e p} =>
        (ASDGeometry.endVector G e p.val p.property (productTangent r ((Pi.single i 1,0) : EndCoordinates)) : Model 4)) hSub
      have h := hXP r hr ((Pi.single i 1,0) : EndCoordinates)
      rw [show A.symm r = slice b from hQleft b] at h
      have hh := h.trans hNative
      rw [hvel] at hh
      exact hh
  run_tac do liftM <| recordBoundary "ACTUAL_PRODUCT_SPATIAL_LIFT_READY"
  have hSpatialPair (b : B) (j k : Fin 3) :
      g.tensor (slice b) (X (coordinateDirection j) (slice b)) (X (coordinateDirection k) (slice b)) =
        patchedConeCoordinateGram Kb (ν : ℝ) z₀ b j k := by
    as_aux_lemma =>
      let r := coordinate b
      have hr := hCoordA b
      have hCB : (b.val,tm) ∈ productChart.source := ⟨b.property,mem_univ _⟩
      have hc : productChart.symm r = (b.val,tm) := by
        have hx := productChart.left_inv hCB
        have hr' : productChart (b.val,tm) = r := rfl
        rw [hr'] at hx
        exact hx
      have hb : bOf r hr = b := Subtype.ext (congrArg Prod.fst hc)
      have h := hPair r hr (coordinateDirection j) (coordinateDirection k)
      rw [show A.symm r = slice b from hQleft b, hb] at h
      change g.tensor (slice b) (X (coordinateDirection j) (slice b)) (X (coordinateDirection k) (slice b)) =
        0*0 + patchedConeCoordinateGram Kb (ν : ℝ) z₀ b j k at h
      simpa only [zero_mul,zero_add] using h

  have hComm (components b : EndCoordinates) :
      _root_.VectorField.mlieBracket (𝓡 4) (X components) (X b) centre = 0 :=
    pullback_constant_coordinates_commute A centre
      ((hA centre hqA).contMDiffAt (A.open_source.mem_nhds hqA)) components b
  have spatial_pairing_unchanged_in_time (r s : EndCoordinates) (hr : r ∈ A.target) (hs : s ∈ A.target)
      (hSpace : r.1 = s.1) (i j : Fin 3) :
      g.tensor (A.symm r) (X (coordinateDirection i) (A.symm r)) (X (coordinateDirection j) (A.symm r)) =
        g.tensor (A.symm s) (X (coordinateDirection i) (A.symm s)) (X (coordinateDirection j) (A.symm s)) := by
    have hb : bOf r hr = bOf s hs :=
      Subtype.ext (congrArg (fun x : R3 => sp.symm x) hSpace)
    rw [hPair r hr,hPair s hs,hb]
  have hConstantTime (i j : Fin 3) :
      mvfderiv (𝓡 4) (fun p => g.tensor p (X (coordinateDirection i) p) (X (coordinateDirection j) p)) centre (timeField centre) = 0 := by
    as_aux_lemma =>
      let x := A centre
      have hx := A.map_source hqA
      have hqx : A.symm x = centre := A.left_inv hqA
      let m (p : P) := g.tensor p (X (coordinateDirection i) p) (X (coordinateDirection j) p)
      have hline : (fun t : ℝ => m (A.symm (x.1,x.2+t))) =ᶠ[𝓝 0] fun _ => m (A.symm x) := by
        have hc : Continuous (fun t : ℝ => (x.1,x.2+t) : ℝ → EndCoordinates) :=
          continuous_const.prodMk (continuous_const.add continuous_id)
        have hn : ∀ᶠ t in 𝓝 (0 : ℝ), (x.1,x.2+t) ∈ A.target := by
          apply (A.open_target.preimage hc).mem_nhds
          change (x.1,x.2 + 0) ∈ A.target
          rw [add_zero]
          exact hx
        filter_upwards [hn] with t ht'
        let r : EndCoordinates := (x.1,x.2+t)
        have hr : r ∈ A.target := ht'
        exact spatial_pairing_unchanged_in_time r x hr hx rfl i j
      have h := metric_time_direction_derivative_zero A.symm x m
        (((hAi x hx).contMDiffAt (A.open_target.mem_nhds hx)).mdifferentiableAt (by simp)) hline
      rw [hqx] at h
      rw [show timeField centre = _ from hXInv centre hqA (0,1)]
      exact h
  let data : SpatialEndChartData Kb (ν : ℝ) z₀ y q (fun b => spatialLift G e tm b (hp b)) g :=
    { chart := A
      X := X
      centreIn := hqA
      chartSmooth := hA
      inverseSmooth := hAi
      fieldInverse := hXInv
      fieldSmooth := hXS
      sliceSmooth := hQat
      sliceDerivative := hQdiff
      liftValue := hLiftQ
      spatialPairing := hSpatialPair
      timePairing := hTimePair
      commute := hComm
      spaceTimeDerivative := hConstantTime }
  run_tac do liftM <| recordBoundary "ACTUAL_SPACE_CHART_CALCULUS_BODY_READY"
  exact ⟨data⟩

run_cmd recordCheckedBoundary "actual_product_fields_from_chart_reads" "ACTUAL_PRODUCT_FIELDS_FROM_READS_KERNEL_CHECKED"

run_cmd recordBoundary "ACTUAL_SPACE_CHART_CALCULUS_TYPE_BEGIN"

set_option linter.unusedTactic false in
/- A proof's asynchronous info tree can arrive after the tactic-coverage lint. -/
set_option linter.unreachableTactic false in
set_option Elab.async true in
private theorem actual_end_spatial_chart_calculus {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (ν : ℕ) (D : ASDGeometry.MetricData G)
    (_hProduct : ASDGeometry.ProductEndNormalForm G ν D) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let cyl := UnitS3 × Completion.PositiveTime;
    let off := fun e z =>
      ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk);
    let g := D.metric;
    ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ p, p ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (z₀ : Circle) (tm : Completion.PositiveTime), 1 < tm.val →
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := Complement Kb;
    ∀ (hp : ∀ y : B, off e (y.val,tm)) (y : B),
    let q := fun b : B => ASDGeometry.endPoint G e (b.val,tm) (hp b);
    Nonempty (SpatialEndChartData Kb (ν : ℝ) z₀ y q (fun b => spatialLift G e tm b (hp b)) g) := by
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro cyl off g e U hU hRegion z₀ tm ht Kb B hp y q
  let sp := spatialChart Kb z₀
  let tc := Completion.positiveTimeOpen.openPartialHomeomorphSubtypeCoe ⟨tm⟩
  let productChart := sp.prod tc
  obtain ⟨endChart, _, _, hA, hAi, hPublishedSlice, hDom, hSymmRead, hAinvVal⟩ :=
    published_end_chart_in_the_same_named_coordinates G e U hU hRegion z₀ tm ht hp y
  let A := endChart.trans productChart
  run_tac do liftM <| recordBoundary "ACTUAL_PUBLISHED_B1068_READS_CONSUMED"
  exact actual_product_fields_from_chart_reads G ν D _hProduct e z₀ tm hp y A
    (fun _ hr => hr.1) hA hAi hPublishedSlice hDom hSymmRead hAinvVal

run_cmd recordCheckedBoundary "actual_end_spatial_chart_calculus" "ACTUAL_SPACE_CHART_CALCULUS_KERNEL_CHECKED"

run_cmd recordBoundary "ACTUAL_PURE_SPACE_GEOMETRY_TYPE_BEGIN"

set_option linter.unusedTactic false in
/- A proof's asynchronous info tree can arrive after the tactic-coverage lint. -/
set_option linter.unreachableTactic false in
set_option Elab.async true in
private theorem actual_end_spatial_geometry {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (ν : ℕ) (D : ASDGeometry.MetricData G)
    (_hProduct : ASDGeometry.ProductEndNormalForm G ν D) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let cyl := UnitS3 × Completion.PositiveTime;
    let off := fun e z =>
      ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk);
    let g := D.metric;
    ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ p, p ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (z₀ : Circle) (tm : Completion.PositiveTime), 1 < tm.val →
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := Complement Kb;
    ∀ (hp : ∀ y : B, off e (y.val,tm)) (y : B),
    let q := fun b : B => ASDGeometry.endPoint G e (b.val,tm) (hp b);
    Nonempty (SpatialConnectionData Kb (ν : ℝ) z₀ y q (fun b => spatialLift G e tm b (hp b)) g) := by
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro cyl off g e U hU hRegion z₀ tm ht Kb B hp y q
  obtain ⟨chartData⟩ := actual_end_spatial_chart_calculus G ν D _hProduct e U hU hRegion z₀ tm ht hp y
  let slice := q
  let centre := slice y
  let A := chartData.chart
  let X := chartData.X
  let timeField := X (0,1)
  let coordinateDirection (i : Fin 3) : EndCoordinates := (Pi.single i 1,0)
  have hqA : centre ∈ A.source := chartData.centreIn
  have hA : ContMDiffOn (𝓡 4) 𝓘(ℝ,EndCoordinates) ∞ A A.source := chartData.chartSmooth
  have hAi : ContMDiffOn 𝓘(ℝ,EndCoordinates) (𝓡 4) ∞ A.symm A.target := chartData.inverseSmooth
  have hXInv (p : P) (hpA : p ∈ A.source) (v : EndCoordinates) :
      X v p = mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) A.symm (A p) v :=
    chartData.fieldInverse p hpA v
  have hXS (v : EndCoordinates) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,X v p⟩ : TangentBundle (𝓡 4) P)) A.source := chartData.fieldSmooth v
  have hQat (b : B) : ContMDiffAt (𝓡 3) (𝓡 4) ∞ slice b := chartData.sliceSmooth b
  have hQdiff (b : B) (i : Fin 3) : mfderiv (𝓡 3) (𝓡 4) slice b (bframe Kb z₀ b i) =
      X (coordinateDirection i) (slice b) := chartData.sliceDerivative b i
  have hLiftQ (b : B) (i : Fin 3) :
      X (coordinateDirection i) (slice b) = spatialLift G e tm b (hp b) (bframe Kb z₀ b i) :=
    chartData.liftValue b i
  have hSpatialPair (b : B) (j k : Fin 3) :
      g.tensor (slice b) (X (coordinateDirection j) (slice b)) (X (coordinateDirection k) (slice b)) =
        patchedConeCoordinateGram Kb (ν : ℝ) z₀ b j k :=
    chartData.spatialPairing b j k
  have hTimePair (p : P) (hpA : p ∈ A.source) (v : EndCoordinates) :
      g.tensor p (X v p) (timeField p) = v.2 := chartData.timePairing p hpA v
  have hComm (v w : EndCoordinates) :
      _root_.VectorField.mlieBracket (𝓡 4) (X v) (X w) centre = 0 := chartData.commute v w
  have hConstantTime (i j : Fin 3) :
      mvfderiv (𝓡 4) (fun p => g.tensor p (X (coordinateDirection i) p) (X (coordinateDirection j) p))
        centre (timeField centre) = 0 := chartData.spaceTimeDerivative i j
  have hXDf (components : EndCoordinates) :=
    ((hXS components centre hqA).contMDiffAt (A.open_source.mem_nhds hqA)).mdifferentiableAt (by simp)
  let L (i j : Fin 3) := CovariantSobolev.leviCivitaFormula g (X (coordinateDirection j)) (X (coordinateDirection i)) centre
  have hLCtime (i j : Fin 3) : g.tensor centre (L i j) (timeField centre) = 0 := by
    have hSource : ∀ᶠ p in 𝓝 centre, p ∈ A.source := A.open_source.mem_nhds hqA
    have h₁ : (fun p => g.tensor p (X (coordinateDirection j) p) (timeField p)) =ᶠ[𝓝 centre] fun _ => (0 : ℝ) :=
      hSource.mono fun p hp => hTimePair p hp (coordinateDirection j)
    have h₂ : (fun p => g.tensor p (timeField p) (X (coordinateDirection i) p)) =ᶠ[𝓝 centre] fun _ => (0 : ℝ) :=
      hSource.mono fun p hp =>
        (g.symmetric p _ _).trans (hTimePair p hp (coordinateDirection i))
    dsimp only [L]
    rw [LeviCivitaKoszul.koszul g centre (X (coordinateDirection i)) (X (coordinateDirection j)) timeField
      (hXDf _) (hXDf _) (hXDf (0,1)),
      scalar_germ_mvfderiv centre h₁, scalar_germ_mvfderiv centre h₂,
      hConstantTime i j,
      show _root_.VectorField.mlieBracket (𝓡 4) (X (coordinateDirection i)) timeField centre = 0 from hComm _ _,
      hComm (coordinateDirection j) (coordinateDirection i),
      show _root_.VectorField.mlieBracket (𝓡 4) timeField (X (coordinateDirection j)) centre = 0 from hComm _ _]
    simp [mvfderiv_const]
  have hLCsym (i j : Fin 3) : L i j = L j i := by
    have h := LeviCivitaKoszul.torsion_free g centre (X (coordinateDirection i)) (X (coordinateDirection j)) (hXDf _) (hXDf _)
    change L i j - L j i = _ at h
    rw [hComm] at h
    exact sub_eq_zero.mp h
  let components (i j : Fin 3) : EndCoordinates := mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) A centre (L i j)
  let Γ (i : Fin 3) : Mat3 := fun j k => (components i j).1 k
  have hΓsym (i j k : Fin 3) : Γ i j k = Γ j i k := by
    exact congrArg (fun v => (mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) A centre v).1 k) (hLCsym i j)
  have hSpace (i j : Fin 3) :
      L i j = ∑ k : Fin 3, Γ i j k • X (coordinateDirection k) centre := by
    have hRead : X (components i j) centre = L i j := by
      rw [hXInv centre hqA]
      exact DFunLike.congr_fun (coordinate_inverse_differentials A hA hAi centre hqA).2 (L i j)
    have h0 : (components i j).2 = 0 := by
      rw [← hTimePair centre hqA (components i j),hRead]
      exact hLCtime i j
    have heq : (∑ k : Fin 3, Γ i j k • coordinateDirection k) = components i j := by
      apply Prod.ext
      · funext k
        fin_cases k <;> simp [Fin.sum_univ_three,Γ,coordinateDirection]
      · simp [Fin.sum_univ_three,coordinateDirection,h0]
    rw [← hRead, hXInv centre hqA, ← heq, map_sum]
    simp only [map_smul,hXInv centre hqA]
  have hMetric (i : Fin 3) :
      Matrix.of (mvfderiv (𝓡 3) (patchedConeCoordinateGram Kb (ν : ℝ) z₀) y (bframe Kb z₀ y i)) =
        Γ i * patchedConeCoordinateGram Kb (ν : ℝ) z₀ y + patchedConeCoordinateGram Kb (ν : ℝ) z₀ y * (Γ i)ᵀ := by
    let M := patchedConeCoordinateGram Kb (ν : ℝ) z₀
    have hM := coordinateGram_smooth Kb (ν : ℝ) z₀
    ext j k
    change mvfderiv (𝓡 3) M y (bframe Kb z₀ y i) j k =
      (Γ i * M y + M y * (Γ i)ᵀ) j k
    rw [← mvderiv_mat_entry Kb M y ((hM y).mdifferentiableAt (by simp))]
    let m (p : P) := g.tensor p (X (coordinateDirection j) p) (X (coordinateDirection k) p)
    have hm : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) m centre := by
      have h := LeviCivitaSmooth.metric_pairing_contMDiffOn g A.source A.open_source
        (X (coordinateDirection j)) (X (coordinateDirection k)) (hXS _) (hXS _)
      exact ((h centre hqA).contMDiffAt (A.open_source.mem_nhds hqA)).mdifferentiableAt (by simp)
    have heq : (fun b => M b j k) = m ∘ slice := funext fun b => (hSpatialPair b j k).symm
    rw [heq, mvfderiv_comp_apply y hm ((hQat y).mdifferentiableAt (by simp)), hQdiff]
    change mvfderiv (𝓡 4) (fun p => g.tensor p (X (coordinateDirection j) p) (X (coordinateDirection k) p)) centre
      (X (coordinateDirection i) centre) = _
    rw [LeviCivitaKoszul.metric_compatible g centre (X (coordinateDirection i)) (X (coordinateDirection j)) (X (coordinateDirection k))
      (hXDf _) (hXDf _) (hXDf _),
      show CovariantSobolev.leviCivitaFormula g (X (coordinateDirection j)) (X (coordinateDirection i)) centre = L i j from rfl,
      show CovariantSobolev.leviCivitaFormula g (X (coordinateDirection k)) (X (coordinateDirection i)) centre = L i k from rfl,
      hSpace,hSpace]
    simp only [map_sum,map_smul,sum_apply,smul_apply,
      smul_eq_mul,Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply]
    change (∑ l : Fin 3, Γ i j l * g.tensor (slice y) (X (coordinateDirection l) (slice y)) (X (coordinateDirection k) (slice y))) +
      (∑ l : Fin 3, Γ i k l * g.tensor (slice y) (X (coordinateDirection j) (slice y)) (X (coordinateDirection l) (slice y))) = _
    simp_rw [hSpatialPair]
    congr 1
    exact Finset.sum_congr rfl (fun l _ => mul_comm _ _)
  have hGlobal (i : Fin 3) :
      ∃ Y : CovariantSobolev.VectorField (n := 4) (M := P),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun p => (⟨p,Y p⟩ : TangentBundle (𝓡 4) P)) ∧
        Y =ᶠ[𝓝 centre] X (coordinateDirection i) :=
    original_local_smooth_section_has_global_germ
      (F := Model 4) (V := TangentSpace (𝓡 4) (M := P))
      A.source A.open_source centre hqA (X (coordinateDirection i)) (hXS _)
  obtain ⟨Y,hYSpec⟩ := Classical.axiomOfChoice hGlobal
  have hY (i : Fin 3) := (hYSpec i).1
  have hYG (i : Fin 3) : Y i =ᶠ[𝓝 centre] X (coordinateDirection i) := (hYSpec i).2
  have hYRead (i : Fin 3) : Y i centre = X (coordinateDirection i) centre := (hYG i).eq_of_nhds
  have hYGerm : ∀ᶠ b in 𝓝 y, ∀ i, Y i (slice b) = spatialLift G e tm b (hp b) (bframe Kb z₀ b i) := by
    rw [Filter.eventually_all]
    intro i
    have h := (hYG i).comp_tendsto (hQat y).continuousAt.tendsto
    filter_upwards [h] with b hb
    exact hb.trans (hLiftQ b i)
  have hLC (i j : Fin 3) : CovariantSobolev.leviCivitaFormula g (Y j) (Y i) centre =
      ∑ k : Fin 3, Γ i j k • Y k centre := by
    rw [original_native_levi_civita_eq_of_field_germs G g centre (Y i) (X (coordinateDirection i))
      (Y j) (X (coordinateDirection j)) (hYG i) (hYG j)]
    simpa only [hYRead] using hSpace i j
  let data : SpatialConnectionData Kb (ν : ℝ) z₀ y q (fun b => spatialLift G e tm b (hp b)) g :=
    { fields := Y
      coefficients := Γ
      smooth := hY
      liftGerm := hYGerm
      connection := hLC
      symmetric := hΓsym
      metricCompatibility := hMetric }
  run_tac do liftM <| recordBoundary "ACTUAL_PURE_SPACE_GEOMETRY_BODY_READY"
  exact ⟨data⟩

run_cmd recordCheckedBoundary "actual_end_spatial_geometry" "ACTUAL_PURE_SPACE_GEOMETRY_KERNEL_CHECKED"

run_cmd recordBoundary "ACTUAL_SPATIAL_THEOREM_TYPE_BEGIN"

/- The live progress tactics only write their checkpoint. -/
set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
/- A proof's asynchronous info tree can arrive after the tactic-coverage lint. -/
set_option linter.unreachableTactic false in
set_option Elab.async true in
private theorem actual_product_spatial_contraction :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let E := S.bundle;
  let _J := S.adjoint;
  let g := S.metricData.metric;
  let _Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  S.GeometryConditions →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle) (tm : Completion.PositiveTime), 1 < tm.val →
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    let d := nativeSmoothD0 cov hcov;
    let div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov;
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
      ∀ (hp : ∀ y : B, off e (y.val,tm)) (sl : ConeSmoothSection Kb C),
        let read := fun (p : P) (x : ASDAdjoint.Fiber E p) =>
          (idColor (originalActualAdjointEndCoefficient E e p x) : C);
        let q := fun y : B => ASDGeometry.endPoint G e (y.val,tm) (hp y);
        (∀ (y : B) (w : TangentSpace Completion.ambientEndModel (y.val,tm)), w.2 = 0 →
          let v := ASDGeometry.endVector G e (y.val,tm) (hp y) w;
          let Z := ASDGeometry.endSpatialVector G e (y.val,tm) (hp y) w;
          read (q y) (CovariantSobolev.jetAt ad g Dref.val T 1 (q y) ![v]) =
            cov (fun b : B => sl b) y Z) →
        ∀ y : B,
          let Q := q y;
          ∀ (H : (TangentSpace (𝓡 4) Q) [×2]→L[ℝ] ASDAdjoint.Fiber E Q)
            (readL : ASDAdjoint.Fiber E Q →L[ℝ] C),
          (∀ v : Fin 2 → TangentSpace (𝓡 4) Q, H v = CovariantSobolev.jetAt ad g Dref.val T 2 Q v) →
          (∀ x : ASDAdjoint.Fiber E Q, readL x = read Q x) →
          let α := d sl;
          let lift := fun b : B => spatialLift G e tm b (hp b);
          readL (∑ i : Fin 3, ∑ j : Fin 3, raisedEntries Kb (ν : ℝ) z₀ y i j •
            H ![lift y (bframe Kb z₀ y i),lift y (bframe Kb z₀ y j)]) = div α y
:= by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E J g Aref Dref ad cyl off C idColor hGeom e U hU hRegion hν z₀ tm ht
    Kb B A hA hreg cov hcov d div T hT
  intro hp sl read q hSpatial
  intro y Q H readL hh hL α lift
  let σ : ASDAdjoint.Section E := fun b => T b 0
  have hσ : ASDAdjoint.SmoothSection E J σ := original_smooth_scalar_tensor_section E J T hT
  let inc : B → UnitS3 := Subtype.val
  let velocity (b : B) (u : TangentSpace (𝓡 3) b) : TangentSpace Completion.ambientEndModel (b.val,tm) :=
    (mfderiv (𝓡 3) (𝓡 3) inc b u,0)
  have hSpatialCov (b : B) (u : TangentSpace (𝓡 3) b) :
      read (q b) (Dref.val σ (q b) (lift b u)) = cov (fun b' : B => sl b') b u := by
    have h := hSpatial b (velocity b u) rfl
    change read (q b) (CovariantSobolev.jetAt ad g Dref.val T 1 (q b) ![lift b u]) =
      cov (fun b' : B => sl b') b (ASDGeometry.endSpatialVector G e (b.val,tm) (hp b) (velocity b u)) at h
    rw [actual_scalar_first_jet_is_native_derivative E J g Aref Dref,
      spatialLift_spatial_read G e tm b (hp b) u] at h
    exact h
  obtain ⟨coordinates⟩ := actual_end_spatial_geometry G ν S.metricData hGeom.metric.2.2
    e U hU hRegion z₀ tm ht hp y
  let Y := coordinates.fields
  let Γ := coordinates.coefficients
  have hY (i : Fin 3) : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun b => (⟨b,Y i b⟩ : TangentBundle (𝓡 4) P)) :=
    coordinates.smooth i
  have hNear : ∀ᶠ b in 𝓝 y, ∀ j : Fin 3, Y j (q b) = lift b (bframe Kb z₀ b j) :=
    coordinates.liftGerm
  have hLC (i j : Fin 3) : CovariantSobolev.leviCivitaFormula g (Y j) (Y i) Q =
      ∑ k : Fin 3, Γ i j k • Y k Q :=
    coordinates.connection i j
  have hΓ : ∀ i j k, Γ i j k = Γ j i k := coordinates.symmetric
  have hMetric (i : Fin 3) :
      Matrix.of (mvfderiv (𝓡 3) (patchedConeCoordinateGram Kb (ν : ℝ) z₀) y (bframe Kb z₀ y i)) =
        Γ i * patchedConeCoordinateGram Kb (ν : ℝ) z₀ y + patchedConeCoordinateGram Kb (ν : ℝ) z₀ y * (Γ i)ᵀ :=
    coordinates.metricCompatibility i
  run_tac do liftM <| recordBoundary "ACTUAL_PRODUCT_CONNECTION_CHECKED"
  have hDiv : readL (∑ i : Fin 3, ∑ j : Fin 3, raisedEntries Kb (ν : ℝ) z₀ y i j •
      H ![lift y (bframe Kb z₀ y i),lift y (bframe Kb z₀ y j)]) = div α y := by
    have hYAt (j : Fin 3) : Y j Q = lift y (bframe Kb z₀ y j) := hNear.self_of_nhds j
    let R (j : Fin 3) : ASDAdjoint.Section E := fun b => Dref.val σ b (Y j b)
    have hR (j : Fin 3) : ASDAdjoint.SmoothSection E J (R j) :=
      original_native_directional_adjoint_derivative_of_smooth_section_is_smooth E J Aref Dref σ hσ (Y j) (hY j)
    let T₁ (j : Fin 3) : ASDAdjoint.CovariantTensor E 0 := fun b =>
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => TangentSpace (𝓡 4) b) (R j b)
    have hT₁ (j : Fin 3) : CovariantSobolev.SmoothTensor ad (T₁ j) :=
      original_scalar_smooth_tensor_of_section E J (T₁ j) (hR j)
    let a (j : Fin 3) (b : B) := α b (bframe Kb z₀ b j)
    have hα (b : B) (j : Fin 3) : a j b = cov (fun b' : B => sl b') b (bframe Kb z₀ b j) :=
      DFunLike.congr_fun (nativeSmoothD0_apply cov hcov sl b) (bframe Kb z₀ b j)
    have hDerivative (i j : Fin 3) :
        read Q (Dref.val (R j) Q (Y i Q)) = cov (a j) y (bframe Kb z₀ y i) := by
      obtain ⟨hp',sl',hValue',hSpatial'⟩ :=
        OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection.same_original_native_reference_spatial_scalar_jet_is_the_boundary_covariant_derivative
          S hGeom e tm ht (T₁ j) (hT₁ j)
      have heq : (fun b : B => sl' b) =ᶠ[𝓝 y] a j := by
        filter_upwards [hNear] with b hb
        have h := hValue' b
        change sl' b = read (q b) (R j (q b)) at h
        change sl' b = _
        rw [h]
        change read (q b) (Dref.val σ (q b) (Y j (q b))) = _
        rw [hb j, hSpatialCov b (bframe Kb z₀ b j)]
        exact (hα b j).symm
      have hS := hSpatial' y (velocity y (bframe Kb z₀ y i)) rfl
      change read Q (CovariantSobolev.jetAt ad g Dref.val (T₁ j) 1 Q ![lift y (bframe Kb z₀ y i)]) =
        cov (fun b : B => sl' b) y
          (ASDGeometry.endSpatialVector G e (y.val,tm) (hp y) (velocity y (bframe Kb z₀ y i))) at hS
      rw [actual_scalar_first_jet_is_native_derivative E J g Aref Dref,
        spatialLift_spatial_read G e tm y (hp y) (bframe Kb z₀ y i), ← hYAt i] at hS
      have ha := coneOneFormApplied_contMDiffAt Kb α (fun b => bframe Kb z₀ b j) y
        (complementCoordinateFrame_contMDiff Kb z₀ (Pi.single j 1) y)
      have hEqual := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((sl'.contMDiff y).mdifferentiableAt (by simp)) (ha.mdifferentiableAt (by simp)) (by simp) heq
      exact hS.trans (DFunLike.congr_fun hEqual (bframe Kb z₀ y i))
    run_tac do liftM <| recordBoundary "ACTUAL_BOUNDARY_SECOND_DERIVATIVE_PROOF_READY"
    have hFirstAt (j : Fin 3) : readL (Dref.val σ Q (Y j Q)) = a j y := by
      rw [hL,hYAt,hSpatialCov]
      exact (hα y j).symm
    have hHess (i j : Fin 3) :
        readL (H ![lift y (bframe Kb z₀ y i),lift y (bframe Kb z₀ y j)]) =
          cov (a j) y (bframe Kb z₀ y i) - ∑ k : Fin 3, Γ i j k • a k y := by
      rw [← hYAt i, ← hYAt j, hh]
      have h := original_adjoint_scalar_second_jet_native_value E J g Aref Dref T hT
        (Y i) (Y j) (hY i) (hY j) Q
      rw [h, hLC i j]
      simp only [map_sub,map_sum,map_smul]
      change readL (Dref.val (R j) Q (Y i Q)) -
        ∑ k : Fin 3, Γ i j k • readL (Dref.val σ Q (Y k Q)) = _
      simp only [hFirstAt]
      rw [hL]
      exact congrArg (fun x => x - ∑ k : Fin 3, Γ i j k • a k y) (hDerivative i j)
    run_tac do liftM <| recordBoundary "ACTUAL_SPATIAL_HESSIAN_PROOF_READY"
    have hReadRows := apply_linear_to_double_sum readL.toLinearMap
      (fun i j => raisedEntries Kb (ν : ℝ) z₀ y i j)
      (fun i j => H ![lift y (bframe Kb z₀ y i),lift y (bframe Kb z₀ y j)])
      (fun i j => cov (a j) y (bframe Kb z₀ y i) - ∑ k : Fin 3, Γ i j k • a k y)
      hHess
    run_tac do liftM <| recordBoundary "ACTUAL_SPATIAL_LINEAR_READ_READY"
    have hCone := cone_divergence_from_actual_spatial_connection Kb hν.ne' z₀ cov hcov α y Γ hΓ hMetric
    change div α y = _ at hCone
    run_tac do liftM <| recordBoundary "ACTUAL_SPATIAL_CONE_CONTRACTION_READY"
    exact hReadRows.trans hCone.symm
  run_tac do liftM <| recordBoundary "ACTUAL_SPATIAL_DIVERGENCE_PROOF_READY"
  run_tac do liftM <| recordBoundary "ACTUAL_SPATIAL_THEOREM_BODY_READY"
  exact hDiv

run_cmd recordCheckedBoundary "actual_product_spatial_contraction" "ACTUAL_SPATIAL_THEOREM_KERNEL_CHECKED"

run_cmd recordBoundary "ACTUAL_POINTWISE_TYPE_BEGIN"

/- The live progress tactics only write their checkpoint. -/
set_option linter.unusedTactic false in
set_option linter.style.haveILetI false in
/- A proof's asynchronous info tree can arrive after the tactic-coverage lint. -/
set_option linter.unreachableTactic false in
set_option Elab.async true in
private theorem actual_pointwise_product_scalar_split :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => if e then 0 else -S.delta false;
  S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle) (tm : Completion.PositiveTime), 1 < tm.val →
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    let d := nativeSmoothD0 cov hcov;
    let div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov;
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
      ∀ (hp : ∀ y : B, off e (y.val,tm)) (sl : ConeSmoothSection Kb C),
        let read := fun (p : P) (x : ASDAdjoint.Fiber E p) =>
          (idColor (originalActualAdjointEndCoefficient E e p x) : C);
        let q := fun y : B => ASDGeometry.endPoint G e (y.val,tm) (hp y);
        (∀ y : B, sl y = read (q y) (T (q y) 0)) →
        (∀ (y : B) (w : TangentSpace Completion.ambientEndModel (y.val,tm)), w.2 = 0 →
          let v := ASDGeometry.endVector G e (y.val,tm) (hp y) w;
          let Z := ASDGeometry.endSpatialVector G e (y.val,tm) (hp y) w;
          read (q y) (CovariantSobolev.jetAt ad g Dref.val T 1 (q y) ![v]) =
            cov (fun b : B => sl b) y Z) →
        ∀ y : B,
          let timeCurve := fun (s : ℝ) =>
            (y.val, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else tm);
          let coeff := fun (s : ℝ) => (idColor
            (originalModelAdjointCoefficientRetraction
              ((originalActualAdjointEndSection E e
                (fun p => T p 0) (timeCurve s)).restrictScalars ℝ)) : C);
          let spatial := -(div (d sl) y);
          let temporal := deriv (deriv coeff) tm.val;
          ContDiffAt ℝ ∞ coeff tm.val ∧ coeff tm.val = sl y ∧
          read (q y) (Δ T (q y) 0) = spatial - temporal ∧
          read (q y) ((φ (q y))⁻¹ • Δ (fun p : P => φ p • T p) (q y) 0) =
            spatial - temporal - (2 * κ e) • deriv coeff tm.val - (κ e)^2 • sl y
:= by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E J g Aref Dref ad cyl off C idColor Δ φ κ hGeom hWeight e U hU hRegion hν z₀ tm ht
    Kb B A hA hreg cov hcov d div T hT
  intro hp sl read q hValue hSpatial
  intro y timeCurve coeff spatial temporal
  let p := (y.val,tm)
  let Q := q y
  let τ := ASDGeometry.endVector G e p (hp y) (0,1)
  let H : (TangentSpace (𝓡 4) Q) [×2]→L[ℝ] ASDAdjoint.Fiber E Q :=
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 2 Q
  have hh (v : Fin 2 → TangentSpace (𝓡 4) Q) :
      H v = CovariantSobolev.jetAt ad g Dref.val T 2 Q v :=
    congrFun (AdjointHigherCovariantJets.smoothJetTensor_full_value E J g Aref Dref T hT 2 Q) v
  obtain ⟨hsmooth,hvalue,_,htime,hweighted⟩ :=
    OriginalASDEndScalarHasItsLiteralTimeDerivatives.same_original_scalar_temporal_jets_are_the_exact_color_derivatives
      S hGeom hWeight e U hU hRegion T hT p (hp y) ht
  have hCoeff : coeff tm.val = sl y := hvalue.trans (hValue y).symm
  have hTime : temporal = read Q (H ![τ,τ]) := by
    rw [hh]
    exact htime
  let inc : B → UnitS3 := Subtype.val
  let velocity (b : B) (u : TangentSpace (𝓡 3) b) : TangentSpace Completion.ambientEndModel (b.val,tm) :=
    (mfderiv (𝓡 3) (𝓡 3) inc b u,0)
  let lift (b : B) : TangentSpace (𝓡 3) b →L[ℝ] TangentSpace (𝓡 4) (q b) :=
    spatialLift G e tm b (hp b)
  let α := d sl
  let readL : ASDAdjoint.Fiber E Q →L[ℝ] C := idColor.toLinearIsometry.toContinuousLinearMap.comp
    (originalActualAdjointEndCoefficientLinear E e Q)
  have hL (x : ASDAdjoint.Fiber E Q) : readL x = read Q x :=
    congrArg idColor (original_actual_adjoint_end_coefficient_linear_full_value E e Q x)
  have hDiv : readL (∑ i : Fin 3, ∑ j : Fin 3, raisedEntries Kb (ν : ℝ) z₀ y i j •
      H ![lift y (bframe Kb z₀ y i),lift y (bframe Kb z₀ y j)]) = div α y :=
    @actual_product_spatial_contraction K disk ν omega S hGeom e U hU hRegion
      hν z₀ tm ht T hT hp sl hSpatial y H readL hh hL
  have hTimeSpatialZero : ASDGeometry.endSpatialVector G e p (hp y) (0,1) = 0 := by
    unfold ASDGeometry.endSpatialVector
    exact map_zero _
  have hBoundary : ASDGeometry.endBoundaryPoint G e p (hp y) = y := Subtype.ext rfl
  have hZero (u : TangentSpace (𝓡 3) y) : patchedConeInner Kb (ν : ℝ) y u 0 = 0 := by
    have h := patchedConeInner_smul_right Kb (ν : ℝ) (0 : ℝ) y u (0 : TangentSpace (𝓡 3) y)
    simpa only [zero_smul,zero_mul] using h
  have hgTime : g.tensor Q τ τ = 1 := by
    have h := hGeom.metric.2.2 e p ht (hp y) (0,1) (0,1)
    rw [hTimeSpatialZero,hBoundary] at h
    change g.tensor Q τ τ = 1*1 + patchedConeInner Kb (ν : ℝ) y 0 0 at h
    simpa only [mul_one,hZero,add_zero] using h
  have hgMixed (u : TangentSpace (𝓡 3) y) : g.tensor Q (lift y u) τ = 0 := by
    have h := hGeom.metric.2.2 e p ht (hp y) (velocity y u) (0,1)
    rw [hTimeSpatialZero, spatialLift_spatial_read G e tm y (hp y) u,hBoundary] at h
    change g.tensor Q (lift y u) τ = 0*1 + patchedConeInner Kb (ν : ℝ) y u 0 at h
    simpa only [zero_mul,hZero,zero_add] using h
  have hgSpace (u w : TangentSpace (𝓡 3) y) :
      g.tensor Q (lift y u) (lift y w) = patchedConeInner Kb (ν : ℝ) y u w := by
    have h := hGeom.metric.2.2 e p ht (hp y) (velocity y u) (velocity y w)
    rw [spatialLift_spatial_read G e tm y (hp y) u,
      spatialLift_spatial_read G e tm y (hp y) w, hBoundary] at h
    change g.tensor Q (lift y u) (lift y w) = 0*0 + patchedConeInner Kb (ν : ℝ) y u w at h
    simpa only [zero_mul,zero_add] using h
  let V : Fin 4 → TangentSpace (𝓡 4) Q := Fin.cons τ
    (fun j => lift y (patchedConeFrame Kb (ν : ℝ) z₀ y j))
  have hV : ∀ i j : Fin 4, g.tensor Q (V i) (V j) = if i = j then 1 else 0 := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · simpa [V] using hgTime
      · change g.tensor Q τ (lift y (patchedConeFrame Kb (ν : ℝ) z₀ y j')) = _
        rw [g.symmetric,hgMixed,ite_eq_right (Ne.symm (Fin.succ_ne_zero j'))]
    · refine Fin.cases ?_ (fun j' => ?_) j
      · change g.tensor Q (lift y (patchedConeFrame Kb (ν : ℝ) z₀ y i')) τ = _
        rw [hgMixed]
        simp
      · change g.tensor Q (lift y (patchedConeFrame Kb (ν : ℝ) z₀ y i'))
          (lift y (patchedConeFrame Kb (ν : ℝ) z₀ y j')) = _
        rw [hgSpace,patchedConeFrame_inner Kb hν.ne']
        simp only [Fin.succ_inj]
  have hCore : Δ T Q 0 = -(∑ i : Fin 4, H ![V i,V i]) := by
    have h := original_scalar_second_jet_trace E J g Aref Dref T hT Q
    have hDelta : Δ T Q 0 = -(∑ i : Fin 4, ∑ j : Fin 4, (CovariantSobolev.metricGram g Q)⁻¹ i j •
      CovariantSobolev.jetAt ad g Dref.val T 2 Q ![CovariantSobolev.tangentFrame Q i,CovariantSobolev.tangentFrame Q j]) :=
      rfl
    calc
      _ = _ := hDelta
      _ = -(∑ i : Fin 4, CovariantSobolev.jetAt ad g Dref.val T 2 Q
          ![CovariantSobolev.metricFrame g Q i,CovariantSobolev.metricFrame g Q i]) :=
        congrArg Neg.neg h.symm
      _ = -(∑ i : Fin 4, H ![CovariantSobolev.metricFrame g Q i,CovariantSobolev.metricFrame g Q i]) :=
        congrArg Neg.neg (Finset.sum_congr rfl (fun i _ => (hh _).symm))
      _ = _ := congrArg Neg.neg (original_metric_trace_equals_actual_orthonormal_frame g Q H V hV)
  have hRaised := spatial_trace_in_raised_coordinates
    (E := TangentSpace (𝓡 4) Q) (F := ASDAdjoint.Fiber E Q) Kb hν.ne' z₀ y (lift y) H
  have hUnweighted : read Q (Δ T Q 0) = spatial - temporal := by
    rw [← hL,hCore,Fin.sum_univ_succ]
    change readL (-(H ![τ,τ] +
      ∑ j : Fin 3, H ![lift y (patchedConeFrame Kb (ν : ℝ) z₀ y j),lift y (patchedConeFrame Kb (ν : ℝ) z₀ y j)])) = _
    rw [hRaised,
      map_neg, map_add, hDiv, hL, ← hTime]
    change -(temporal + div α y) = -(div α y) - temporal
    abel
  refine ⟨hsmooth,hCoeff,hUnweighted,?_⟩
  change read Q ((φ Q)⁻¹ • Δ (fun b : P => φ b • T b) Q 0) = _
  change read Q ((φ Q)⁻¹ • Δ (fun b : P => φ b • T b) Q 0) =
    read Q (Δ T Q 0) - (2 * κ e) • deriv coeff tm.val - κ e ^ 2 • coeff tm.val at hweighted
  have hFinal := substitute_weighted_read (read Q ((φ Q)⁻¹ • Δ (fun b : P => φ b • T b) Q 0))
    (read Q (Δ T Q 0)) spatial temporal (deriv coeff tm.val) (coeff tm.val) (sl y) (κ e)
    hweighted hUnweighted hCoeff
  run_tac do liftM <| recordBoundary "ACTUAL_WEIGHTED_PROOF_READY"
  run_tac do
    let finalTerm := Lean.mkIdent `hFinal
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $finalTerm))
    liftM <| recordBoundary "PUBLIC_PROOF_TERM_ASSIGNED"
run_cmd recordCheckedBoundary "actual_pointwise_product_scalar_split" "ACTUAL_POINTWISE_KERNEL_CHECKED"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

/- A proof's asynchronous info tree can arrive after the tactic-coverage lint. -/
set_option linter.unreachableTactic false in
set_option Elab.async true in
set_option linter.unusedTactic false in
theorem same_original_reference_scalar_laplacian_splits_on_its_literal_product_colors :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Δ := scalarNativeDeltaCore E J g Aref Dref;
  let φ := S.weight;
  let κ := fun e : Bool => if e then 0 else -S.delta false;
  S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (hν : 0 < (ν : ℝ)) (z₀ : Circle) (tm : Completion.PositiveTime), 1 < tm.val →
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    let d := nativeSmoothD0 cov hcov;
    let div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov;
    ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
      ∃ (hp : ∀ y : B, off e (y.val,tm)) (sl : ConeSmoothSection Kb C),
        let read := fun (p : P) (x : ASDAdjoint.Fiber E p) =>
          (idColor (originalActualAdjointEndCoefficient E e p x) : C);
        let q := fun y : B => ASDGeometry.endPoint G e (y.val,tm) (hp y);
        (∀ y : B, sl y = read (q y) (T (q y) 0)) ∧
        ∀ y : B,
          let timeCurve := fun (s : ℝ) =>
            (y.val, if hs : 0 < s then (⟨s,hs⟩ : Completion.PositiveTime) else tm);
          let coeff := fun (s : ℝ) => (idColor
            (originalModelAdjointCoefficientRetraction
              ((originalActualAdjointEndSection E e
                (fun p => T p 0) (timeCurve s)).restrictScalars ℝ)) : C);
          let spatial := -(div (d sl) y);
          let temporal := deriv (deriv coeff) tm.val;
          ContDiffAt ℝ ∞ coeff tm.val ∧ coeff tm.val = sl y ∧
          read (q y) (Δ T (q y) 0) = spatial - temporal ∧
          read (q y) ((φ (q y))⁻¹ • Δ (fun p : P => φ p • T p) (q y) 0) =
            spatial - temporal - (2 * κ e) • deriv coeff tm.val - (κ e)^2 • sl y
:= by
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro E J g Aref Dref ad cyl off C idColor Δ φ κ hGeom hWeight e U hU hRegion hν z₀ tm ht
    Kb B A hA hreg cov hcov d div T hT
  obtain ⟨hp,sl,hValue,hSpatial⟩ :=
    OriginalASDEndScalarSpatialJetHasItsActualBoundaryConnection.same_original_native_reference_spatial_scalar_jet_is_the_boundary_covariant_derivative
      S hGeom e tm ht T hT
  refine ⟨hp,sl,?_⟩
  intro read q
  refine ⟨hValue,?_⟩
  intro y
  exact @actual_pointwise_product_scalar_split K disk ν omega S hGeom hWeight e U hU hRegion
    hν z₀ tm ht T hT hp sl hValue hSpatial y

run_cmd recordCheckedBoundary "same_original_reference_scalar_laplacian_splits_on_its_literal_product_colors" "EXACT_ORIGINAL_PRODUCT_LAPLACIAN_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndScalarLaplacianHasItsActualProductSplit
