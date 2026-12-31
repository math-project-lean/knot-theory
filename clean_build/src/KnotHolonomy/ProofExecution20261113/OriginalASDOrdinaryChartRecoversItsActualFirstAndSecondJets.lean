import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyCoefficientsNormalizeInTheirSameActualSmallCell
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1232:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_40d9f73fd585_B1232_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113
open scoped Matrix InnerProductSpace

private abbrev V4 := Model 4
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
private abbrev Ix (r k : ℕ) := TensorHSReadout.Index 4 r k
private abbrev W (r k : ℕ) := EuclideanSpace ℝ (Ix r k)

private def dir (i : Fin 4) : V4 := EuclideanSpace.single i (1 : ℝ)

private def matrixLift {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] :
    Matrix J I ℝ →ₗ[ℝ] (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J) where
  toFun m := (Matrix.toEuclideanLin m).toContinuousLinearMap
  map_add' m n := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun (f : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ J) => f v)
      (Matrix.toEuclideanLin.map_add m n)
  map_smul' a m := by
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun (f : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ J) => f v)
      (Matrix.toEuclideanLin.map_smul a m)

private theorem matrixLift_apply {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (m : Matrix J I ℝ) (v : EuclideanSpace ℝ I) :
    matrixLift m v = WithLp.toLp 2 (m.mulVec v.ofLp) := rfl

private theorem matrixLift_smooth {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    {U : Set V4} {m : V4 → Matrix J I ℝ}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun z => m z i j) U) :
    ContDiffOn ℝ ∞ (fun z => matrixLift (m z)) U := by
  have hm : ContDiffOn ℝ ∞ m U :=
    contDiffOn_pi.mpr (fun i => contDiffOn_pi.mpr (h i))
  exact (matrixLift (I := I) (J := J)).toContinuousLinearMap.contDiff.comp_contDiffOn hm

private theorem frame_gram_identity (F A : Mat4)
    (h : ∀ i j, VaryingMetricGramSchmidt.metricPair A
      (WithLp.toLp 2 (F i)) (WithLp.toLp 2 (F j)) = if i = j then 1 else 0) :
    F * A * F.transpose = 1 := by
  ext i j
  rw [Matrix.one_apply, ← h i j]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, VaryingMetricGramSchmidt.metricPair,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem actual_inverse_frame {U : Set V4} (A g : V4 → Mat4)
    (hA : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun z => A z i j) U)
    (hg : ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun z => g z i j) U)
    (hPos : ∀ z ∈ U, Matrix.PosDef ((A z).transpose * A z))
    (hFrame : ∀ z ∈ U, A z * g z * (A z).transpose = 1) :
    (∀ z ∈ U, (A z).det ≠ 0 ∧ (A z)⁻¹ * A z = 1) ∧
    ∀ i j : Fin 4, ContDiffOn ℝ ∞ (fun z => (A z)⁻¹ i j) U := by
  constructor
  · intro z hz
    have hd : (A z).det ≠ 0 := by
      intro hZero
      have hGood := (hPos z hz).det_pos
      rw [Matrix.det_mul, Matrix.det_transpose, hZero, mul_zero] at hGood
      exact (lt_irrefl _ hGood)
    exact ⟨hd, Matrix.nonsing_inv_mul (A z) (isUnit_iff_ne_zero.mpr hd)⟩
  · intro i j
    have hEntry : ContDiffOn ℝ ∞ (fun z => (g z * (A z).transpose) i j) U := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact ContDiffOn.sum fun l _ => (hg i l).mul (hA j l)
    refine hEntry.congr ?_
    intro z hz
    have hRight : A z * (g z * (A z).transpose) = 1 := by
      rw [← Matrix.mul_assoc, hFrame z hz]
    exact congrArg (fun M : Mat4 => M i j) (Matrix.inv_eq_right_inv hRight)

run_cmd recordBoundary "ACTUAL_NATIVE_FRAME_INVERSE"

private def rowSlice (r k : ℕ) (l : Fin 4) : W r (k + 1) →L[ℝ] W r k :=
  matrixLift (fun q γ => if γ = (Fin.cons l q.1, q.2) then 1 else 0)

private theorem rowSlice_apply (r k : ℕ) (l : Fin 4) (y : W r (k + 1)) (q : Ix r k) :
    rowSlice r k l y q = y (Fin.cons l q.1, q.2) := by
  classical
  let m : Matrix (Ix r k) (Ix r (k + 1)) ℝ :=
    fun q γ => if γ = (Fin.cons l q.1, q.2) then 1 else 0
  change matrixLift m y q = _
  rw [matrixLift_apply m y]
  change (∑ γ : Ix r (k + 1), (if γ = (Fin.cons l q.1, q.2) then (1 : ℝ) else 0) *
    y γ) = _
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private def recovery (r k : ℕ) (A : V4 → Mat4) (Z : V4 → Matrix (Ix r (k+1)) (Ix r k) ℝ)
    (i : Fin 4) (z : V4) : (W r k × W r (k+1)) →L[ℝ] W r k :=
  ∑ l : Fin 4, A z i l • (rowSlice r k l).comp
    (ContinuousLinearMap.snd ℝ (W r k) (W r (k+1)) -
      (matrixLift (Z z)).comp (ContinuousLinearMap.fst ℝ (W r k) (W r (k+1))))

private theorem recovery_smooth (r k : ℕ) {U : Set V4}
    {A : V4 → Mat4} {Z : V4 → Matrix (Ix r (k+1)) (Ix r k) ℝ}
    (hA : ∀ i l, ContDiffOn ℝ ∞ (fun z => A z i l) U)
    (hZ : ∀ γ δ, ContDiffOn ℝ ∞ (fun z => Z z γ δ) U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (recovery r k A Z i) U := by
  have hs := matrixLift_smooth hZ
  exact ContDiffOn.sum fun l _ =>
    (hA i l).smul (contDiffOn_const.clm_comp
      (contDiffOn_const.sub (hs.clm_comp contDiffOn_const)))

private theorem recovery_apply (r k : ℕ) (A : V4 → Mat4)
    (Z : V4 → Matrix (Ix r (k+1)) (Ix r k) ℝ)
    (i : Fin 4) (z : V4) (y : W r k × W r (k+1)) :
    recovery r k A Z i z y =
      WithLp.toLp 2 (fun q : Ix r k => ∑ l : Fin 4, A z i l *
        (y.2 (Fin.cons l q.1, q.2) - (Z z).mulVec y.1.ofLp (Fin.cons l q.1, q.2))) := by
  apply PiLp.ext
  intro q
  have hEval : recovery r k A Z i z y =
      ∑ l : Fin 4, A z i l • rowSlice r k l (y.2 - matrixLift (Z z) y.1) := by
    simp only [recovery, sum_apply, smul_apply, ContinuousLinearMap.comp_apply, sub_apply]
    rfl
  rw [hEval]
  change (∑ l : Fin 4, A z i l • rowSlice r k l (y.2 - matrixLift (Z z) y.1)).ofLp q = _
  rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_toLp]
  apply Finset.sum_congr rfl
  intro l _
  change A z i l * rowSlice r k l (y.2 - matrixLift (Z z) y.1) q = _
  rw [rowSlice_apply, PiLp.sub_apply, matrixLift_apply (Z z) y.1]

private theorem inverse_frame_row_sum (A B : Mat4) (hBA : B * A = 1)
    (i : Fin 4) (v : Fin 4 → ℝ) :
    (∑ l : Fin 4, B i l * (∑ j : Fin 4, A l j * v j)) = v i := by
  calc
    _ = (B.mulVec (A.mulVec v)) i := rfl
    _ = ((B * A).mulVec v) i := by rw [Matrix.mulVec_mulVec]
    _ = v i := by rw [hBA, Matrix.one_mulVec]

private def leadingMatrix (r k : ℕ) (A : Mat4) (j : Fin 4) :
    Matrix (Ix r (k+1)) (Ix r k) ℝ :=
  fun γ δ => if δ = (Fin.tail γ.1, γ.2) then A (γ.1 0) j else 0

private theorem leadingMatrix_row (r k : ℕ) (A : Mat4) (j l : Fin 4) (v : W r k)
    (q : Ix r k) :
    (leadingMatrix r k A j).mulVec v.ofLp (Fin.cons l q.1, q.2) = A l j * v q := by
  classical
  simp only [leadingMatrix, Matrix.mulVec, dotProduct, Fin.cons_zero, Fin.tail_cons, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem recover_actual_first_derivative (r k : ℕ)
    (A B : V4 → Mat4) (Z : V4 → Matrix (Ix r (k+1)) (Ix r k) ℝ)
    (z : V4) (hInv : B z * A z = 1) (f : V4 → W r k) (g : V4 → W r (k+1))
    (hOp : (∑ j : Fin 4, WithLp.toLp 2 ((leadingMatrix r k (A z) j).mulVec
        (fderiv ℝ f z (dir j)).ofLp)) + WithLp.toLp 2 ((Z z).mulVec (f z).ofLp) = g z)
    (i : Fin 4) :
    recovery r k B Z i z (f z, g z) = fderiv ℝ f z (dir i) := by
  have hRow (l : Fin 4) (q : Ix r k) :
      g z (Fin.cons l q.1, q.2) - (Z z).mulVec (f z).ofLp (Fin.cons l q.1, q.2) =
        ∑ j : Fin 4, A z l j * (fderiv ℝ f z (dir j)) q := by
    have hValue := congrArg (fun y : W r (k+1) => y (Fin.cons l q.1, q.2)) hOp
    change ((∑ j : Fin 4, WithLp.toLp 2 ((leadingMatrix r k (A z) j).mulVec
        (fderiv ℝ f z (dir j)).ofLp)) + WithLp.toLp 2 ((Z z).mulVec (f z).ofLp)).ofLp
          (Fin.cons l q.1, q.2) = (g z).ofLp (Fin.cons l q.1, q.2) at hValue
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum, Finset.sum_apply] at hValue
    rw [← hValue, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun j _ => leadingMatrix_row r k (A z) j l _ q
  rw [recovery_apply]
  apply PiLp.ext
  intro q
  change (∑ l : Fin 4, B z i l *
    (g z (Fin.cons l q.1, q.2) - (Z z).mulVec (f z).ofLp (Fin.cons l q.1, q.2))) =
      fderiv ℝ f z (dir i) q
  simp only [hRow]
  exact inverse_frame_row_sum (A z) (B z) hInv i (fun j => fderiv ℝ f z (dir j) q)

run_cmd recordBoundary "BOTH_RANKS_ACTUAL_COORDINATE_RECOVERY"

section Hessian
variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private def firstTwo : (X × (Y × Z)) →L[ℝ] X × Y :=
  (ContinuousLinearMap.fst ℝ X (Y × Z)).prod
    ((ContinuousLinearMap.fst ℝ Y Z).comp (ContinuousLinearMap.snd ℝ X (Y × Z)))

private def hessianRecovery (D0 : Fin 4 → V4 → (X × Y) →L[ℝ] X)
    (D1 : Fin 4 → V4 → (Y × Z) →L[ℝ] Y) (i j : Fin 4) (z : V4) :
    (X × (Y × Z)) →L[ℝ] X :=
  ((fderiv ℝ (D0 j) z (dir i)).comp firstTwo) +
    (D0 j z).comp (((D0 i z).comp firstTwo).prod
      ((D1 i z).comp (ContinuousLinearMap.snd ℝ X (Y × Z))))

private theorem hessianRecovery_value (D0 : Fin 4 → V4 → (X × Y) →L[ℝ] X)
    (D1 : Fin 4 → V4 → (Y × Z) →L[ℝ] Y) (i j : Fin 4) (z : V4)
    (y : X × (Y × Z)) :
    hessianRecovery D0 D1 i j z y =
      (fderiv ℝ (D0 j) z (dir i)) (y.1,y.2.1) +
        D0 j z (D0 i z (y.1,y.2.1), D1 i z y.2) := rfl

private theorem hessianRecovery_smooth {U : Set V4} (hU : IsOpen U)
    {D0 : Fin 4 → V4 → (X × Y) →L[ℝ] X} {D1 : Fin 4 → V4 → (Y × Z) →L[ℝ] Y}
    (hD0 : ∀ i, ContDiffOn ℝ ∞ (D0 i) U) (hD1 : ∀ i, ContDiffOn ℝ ∞ (D1 i) U)
    (i j : Fin 4) : ContDiffOn ℝ ∞ (hessianRecovery D0 D1 i j) U := by
  have hF : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (D0 j) z) U :=
    (hD0 j).fderiv_of_isOpen hU (by simp)
  have hD : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (D0 j) z (dir i)) U :=
    hF.clm_apply contDiffOn_const
  have h0 : ContDiffOn ℝ ∞ (fun z => (D0 i z).comp (firstTwo (X := X) (Y := Y) (Z := Z))) U :=
    (hD0 i).clm_comp contDiffOn_const
  have h1 : ContDiffOn ℝ ∞ (fun z => (D1 i z).comp (ContinuousLinearMap.snd ℝ X (Y × Z))) U :=
    (hD1 i).clm_comp contDiffOn_const
  have hP : ContDiffOn ℝ ∞ (fun z => ((D0 i z).comp firstTwo).prod
      ((D1 i z).comp (ContinuousLinearMap.snd ℝ X (Y × Z)))) U := by
    exact (ContinuousLinearMap.prodL (𝕜 := ℝ) (E := X × (Y × Z))
      (F := X) (G := Y) ℝ).toContinuousLinearMap.contDiff.comp_contDiffOn (h0.prodMk h1)
  exact (hD.clm_comp contDiffOn_const).add ((hD0 j).clm_comp hP)

private theorem first_derivative_chain {U : Set V4} (hU : IsOpen U)
    {D0 : Fin 4 → V4 → (X × Y) →L[ℝ] X} {D1 : Fin 4 → V4 → (Y × Z) →L[ℝ] Y}
    (hD0 : ∀ i, ContDiffOn ℝ ∞ (D0 i) U)
    {f0 : V4 → X} {f1 : V4 → Y} {f2 : V4 → Z}
    (h0 : ContDiffOn ℝ ∞ f0 U) (h1 : ContDiffOn ℝ ∞ f1 U)
    (hFirst : ∀ z ∈ U, ∀ i, D0 i z (f0 z,f1 z) = fderiv ℝ f0 z (dir i) ∧
        D1 i z (f1 z,f2 z) = fderiv ℝ f1 z (dir i))
    (z : V4) (hz : z ∈ U) (i j : Fin 4) :
    hessianRecovery D0 D1 i j z (f0 z,(f1 z,f2 z)) =
        fderiv ℝ (fun x => fderiv ℝ f0 x (dir j)) z (dir i) := by
  have hn := hU.mem_nhds hz
  have hLocal : (fun x => fderiv ℝ f0 x (dir j)) =ᶠ[𝓝 z]
      fun x => D0 j x (f0 x, f1 x) := by
    filter_upwards [hn] with x hx
    exact (hFirst x hx j).1.symm
  have hf0 := ((h0.contDiffAt hn).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
  have hf1 := ((h1.contDiffAt hn).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
  have hD := (((hD0 j).contDiffAt hn).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasFDerivAt
  have hApply := (hD.clm_apply (hf0.prodMk hf1)).fderiv
  rw [hLocal.fderiv_eq, hApply, hessianRecovery_value, (hFirst z hz i).1, (hFirst z hz i).2]
  exact add_comm _ _

private theorem compact_recovery_bound {U Q : Set V4} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    {D0 : Fin 4 → V4 → (X × Y) →L[ℝ] X} {D1 : Fin 4 → V4 → (Y × Z) →L[ℝ] Y}
    {H : Fin 4 → Fin 4 → V4 → (X × (Y × Z)) →L[ℝ] X}
    (hD0 : ∀ i, ContDiffOn ℝ ∞ (D0 i) U) (hD1 : ∀ i, ContDiffOn ℝ ∞ (D1 i) U)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (H i j) U) :
    ∃ M > (0 : ℝ), ∀ z ∈ Q, (∀ i, ‖D0 i z‖ ≤ M ∧ ‖D1 i z‖ ≤ M) ∧
      ∀ i j, ‖H i j z‖ ≤ M := by
  let n (z : V4) := (∑ i : Fin 4, ‖D0 i z‖) + (∑ i : Fin 4, ‖D1 i z‖) +
    ∑ i : Fin 4, ∑ j : Fin 4, ‖H i j z‖
  have hCont : ContinuousOn n Q := by
    refine (?_ : ContinuousOn n U).mono hQU
    exact ((continuousOn_finsetSum _ fun i _ => (hD0 i).continuousOn.norm).add
      (continuousOn_finsetSum _ fun i _ => (hD1 i).continuousOn.norm)).add
      (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => (hH i j).continuousOn.norm)
  obtain ⟨b, hb⟩ := hQ.bddAbove_image hCont
  refine ⟨max 1 b, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z hz
  have hn : n z ≤ max 1 b := (hb ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  have hn0 : 0 ≤ ∑ i : Fin 4, ‖D0 i z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hn1 : 0 ≤ ∑ i : Fin 4, ‖D1 i z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hnH : 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, ‖H i j z‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hu0 (i : Fin 4) : ‖D0 i z‖ ≤ ∑ l : Fin 4, ‖D0 l z‖ :=
    Finset.single_le_sum (fun l _ => norm_nonneg (D0 l z)) (Finset.mem_univ i)
  have hu1 (i : Fin 4) : ‖D1 i z‖ ≤ ∑ l : Fin 4, ‖D1 l z‖ :=
    Finset.single_le_sum (fun l _ => norm_nonneg (D1 l z)) (Finset.mem_univ i)
  have huH (i j : Fin 4) : ‖H i j z‖ ≤ ∑ l : Fin 4, ∑ k : Fin 4, ‖H l k z‖ :=
    (Finset.single_le_sum (fun k _ => norm_nonneg (H i k z)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => norm_nonneg (H l k z))
        (Finset.mem_univ i))
  dsimp only [n] at hn
  exact ⟨fun i => ⟨by linarith [hu0 i], by linarith [hu1 i]⟩, fun i j => by linarith [huH i j]⟩

end Hessian

run_cmd recordBoundary "DERIVATIVE_OF_THE_SAME_FIRST_RECOVERY_AND_COMPACT_BOUNDS"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_actual_regular_frame_recovers_the_same_first_and_second_coordinate_jets :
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
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  (∀ p : P, 0 < S.weight p) →
  ∀ a : P,
    let V := Model 4;
    let I := fun k : ℕ => TensorHSReadout.Index 4 ASDDomains.coefficientDimension k;
    let W := fun k : ℕ => EuclideanSpace ℝ (I k);
    let c := extChartAt (𝓡 4) a;
    let U := AdjointTensorChartReadout.chartDomain E J a;
    let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let bF := stdOrthonormalBasis ℝ ad;
    let A : V → Matrix (Fin 4) (Fin 4) ℝ := fun z => ((fun i j : Fin 4 =>
      (ChartSmoothMetricFrame.frameCoeff g a z i).ofLp j) : Matrix (Fin 4) (Fin 4) ℝ);
    let AI := fun z : V =>
      @Inv.inv (Matrix (Fin 4) (Fin 4) ℝ) Matrix.inv (A z);
    let Zero := fun k z => AdjointTensorLocalOperator.zeroOrderMatrix E J g Aref Dref a bF k z;
    let Recover := fun (k : ℕ) (i : Fin 4) (z : V) (y : W k × W (k+1)) =>
      (WithLp.toLp 2 (fun q : I k => ∑ l : Fin 4, AI z i l *
        (y.2 (Fin.cons l q.1, q.2) - (Zero k z).mulVec (WithLp.ofLp y.1) (Fin.cons l q.1, q.2))) : W k);
    IsOpen U ∧ c a ∈ U ∧
    (∀ z ∈ U, (A z).det ≠ 0 ∧ AI z * A z = 1) ∧
    ∃ (D0 : Fin 4 → V → (W 0 × W 1) →L[ℝ] W 0)
      (D1 : Fin 4 → V → (W 1 × W 2) →L[ℝ] W 1)
      (H : Fin 4 → Fin 4 → V → (W 0 × (W 1 × W 2)) →L[ℝ] W 0),
      (∀ i, ContDiffOn ℝ ∞ (D0 i) U ∧ ContDiffOn ℝ ∞ (D1 i) U) ∧
      (∀ i j, ContDiffOn ℝ ∞ (H i j) U) ∧
      (∀ i z, z ∈ U →
        (∀ y : W 0 × W 1, D0 i z y = Recover 0 i z y) ∧
        (∀ y : W 1 × W 2, D1 i z y = Recover 1 i z y)) ∧
      (∀ i j z, z ∈ U → ∀ y : W 0 × (W 1 × W 2),
        H i j z y =
          (fderiv ℝ (D0 j) z (d i)) (y.1,y.2.1) +
            D0 j z (D0 i z (y.1,y.2.1), D1 i z y.2)) ∧
      (∀ (T : ASDAdjoint.CovariantTensor E 0)
        (hT : CovariantSobolev.SmoothTensor ad T),
        let f0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a bF
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 0);
        let f1 := AdjointTensorChartReadout.localReadout E J (p := 1) g a bF
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 1);
        let f2 := AdjointTensorChartReadout.localReadout E J (p := 2) g a bF
          (AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 2);
        ContDiffOn ℝ ∞ f0 U ∧ ContDiffOn ℝ ∞ f1 U ∧ ContDiffOn ℝ ∞ f2 U ∧
        ∀ z ∈ U,
          (∀ i, D0 i z (f0 z,f1 z) = fderiv ℝ f0 z (d i) ∧
            D1 i z (f1 z,f2 z) = fderiv ℝ f1 z (d i)) ∧
          ∀ i j, H i j z (f0 z,(f1 z,f2 z)) =
            fderiv ℝ (fun x => fderiv ℝ f0 x (d j)) z (d i)) ∧
      ∀ Q : Set V, IsCompact Q → Q ⊆ U →
        ∃ M > (0 : ℝ), ∀ z ∈ Q,
          (∀ i, ‖D0 i z‖ ≤ M ∧ ‖D1 i z‖ ≤ M) ∧
          ∀ i j, ‖H i j z‖ ≤ M


:= by
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  letI : MeasurableSpace P := borel P
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let ad := ASDAdjoint.AdjointModel
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      let target ← Lean.Meta.whnfR (← goal.getType)
      Lean.Elab.Tactic.replaceMainGoal [← goal.change target]
  intro hGeom hw hwPos a V I Wd c U d bF A AI Zero Recover
  obtain ⟨hU, hCenter, _, _, _, hPos, _⟩ :=
    OriginalASDOrdinaryBodyCoefficientsNormalizeInTheirSameActualSmallCell.the_same_actual_regular_scalar_chart_selects_its_normalized_physical_cell
      S hGeom hw hwPos a
  let gram : V → Mat4 := CovariantSobolev.chartMetric g a
  have hGram (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => gram z i j) U :=
    (ChartMetricCoefficients.chartMetric_smooth g a i j).mono (fun _ hx => hx.1)
  have hRows (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => A z i j) U :=
    (ChartSmoothMetricFrame.frameCoeff_entry_smooth g a i j).mono (fun _ hx => hx.1)
  have hAtA (z : V) (hz : z ∈ U) : Matrix.PosDef ((A z).transpose * A z) := by
    have heq : (A z).transpose * A z = (fun i j => ∑ l : Fin 4, A z l i * A z l j : Mat4) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [heq]
    exact hPos z hz
  have hFrame (z : V) (hz : z ∈ U) : A z * gram z * (A z).transpose = 1 := by
    apply frame_gram_identity
    intro i j
    exact VaryingMetricGramSchmidt.normalizedFrame_pair c.target
      (CovariantSobolev.chartMetric g a) (ChartSmoothMetricFrame.actual_sym g a)
      (ChartSmoothMetricFrame.actual_pos g a) z hz.1 i j
  have hInv : (∀ z ∈ U, (A z).det ≠ 0 ∧ AI z * A z = 1) ∧
      ∀ i j, ContDiffOn ℝ ∞ (fun z => AI z i j) U :=
    actual_inverse_frame A gram hRows hGram hAtA hFrame
  run_tac liftM (recordBoundary "SAME_B1226_CHART_EXACT_INVERTIBLE_FRAME")
  let r := ASDDomains.coefficientDimension
  let D0 := recovery r 0 AI (Zero 0)
  let D1 := recovery r 1 AI (Zero 1)
  let H := hessianRecovery D0 D1
  have hZero (k : ℕ) (γ : Ix r (k+1)) (δ : Ix r k) :
      ContDiffOn ℝ ∞ (fun z => Zero k z γ δ) U :=
    AdjointTensorLocalOperator.zeroOrderMatrix_contDiffOn E J g Aref Dref a bF k γ δ
  have hD0 (i : Fin 4) : ContDiffOn ℝ ∞ (D0 i) U :=
    recovery_smooth r 0 hInv.2 (hZero 0) i
  have hD1 (i : Fin 4) : ContDiffOn ℝ ∞ (D1 i) U :=
    recovery_smooth r 1 hInv.2 (hZero 1) i
  have hH (i j : Fin 4) : ContDiffOn ℝ ∞ (H i j) U :=
    hessianRecovery_smooth hU hD0 hD1 i j
  refine ⟨hU, hCenter, hInv.1, D0, D1, H, fun i => ⟨hD0 i, hD1 i⟩, hH,
    ?_, ?_, ?_, ?_⟩
  · intro i z _hz
    exact ⟨recovery_apply r 0 AI (Zero 0) i z, recovery_apply r 1 AI (Zero 1) i z⟩
  · intro i j z _hz y
    exact hessianRecovery_value D0 D1 i j z y
  · intro T hT f0 f1 f2
    let T0 := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 0
    let T1 := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 1
    let T2 := AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref T hT 2
    have hT0 : CovariantSobolev.SmoothTensor ad T0 :=
      AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T hT 0
    have hT1 : CovariantSobolev.SmoothTensor ad T1 :=
      AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T hT 1
    have hT2 : CovariantSobolev.SmoothTensor ad T2 :=
      AdjointHigherCovariantJets.smoothJetTensor_smooth E J g Aref Dref T hT 2
    have hF0 : ContDiffOn ℝ ∞ f0 U :=
      AdjointTensorChartReadout.localReadout_smooth E J g a bF T0 hT0
    have hF1 : ContDiffOn ℝ ∞ f1 U :=
      AdjointTensorChartReadout.localReadout_smooth E J g a bF T1 hT1
    have hF2 : ContDiffOn ℝ ∞ f2 U :=
      AdjointTensorChartReadout.localReadout_smooth E J g a bF T2 hT2
    run_tac liftM (recordBoundary "THREE_LITERAL_SMOOTH_JET_READS")
    have hO0 (z : V) (hz : z ∈ U) :
        AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF 0 f0 z = f1 z := by
      have hO := AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout
        E J g Aref Dref a bF 0 T0 hT0 z hz
      have hNext := AdjointHigherCovariantJets.smoothJetTensor_succ E J g Aref Dref T hT 0
      have hRead := congrArg (fun jet : ASDAdjoint.CovariantTensor E 1 =>
        AdjointTensorChartReadout.localReadout E J g a bF jet z) hNext
      exact hO.trans hRead.symm
    have hO1 (z : V) (hz : z ∈ U) :
        AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF 1 f1 z = f2 z := by
      have hO := AdjointTensorLocalOperator.tensorOperator_eq_firstTensor_readout
        E J g Aref Dref a bF 1 T1 hT1 z hz
      have hNext := AdjointHigherCovariantJets.smoothJetTensor_succ E J g Aref Dref T hT 1
      have hRead := congrArg (fun jet : ASDAdjoint.CovariantTensor E 2 =>
        AdjointTensorChartReadout.localReadout E J g a bF jet z) hNext
      exact hO.trans hRead.symm
    run_tac liftM (recordBoundary "ACTUAL_CFC_SUCCESSOR_AT_FIXED_RANKS_ZERO_AND_ONE")
    have hRecover (k : ℕ) (z : V) (hz : z ∈ U) {f : V → Wd k} {fnext : V → Wd (k+1)}
        (hOp : AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF k f z = fnext z)
        (i : Fin 4) :
        recovery r k AI (Zero k) i z (f z, fnext z) = fderiv ℝ f z (d i) := by
      apply recover_actual_first_derivative r k A AI (Zero k) z (hInv.1 z hz).2 f fnext _ i
      rw [AdjointTensorLocalOperator.tensorOperator_full_value] at hOp
      simp only [EuclideanSpace.basisFun_apply] at hOp
      exact hOp
    run_tac liftM (recordBoundary "SAME_PHYSICAL_OPERATOR_ROW_FORMULA")
    have hFirst (z : V) (hz : z ∈ U) (i : Fin 4) :
        D0 i z (f0 z,f1 z) = fderiv ℝ f0 z (d i) ∧
          D1 i z (f1 z,f2 z) = fderiv ℝ f1 z (d i) :=
      ⟨hRecover 0 z hz (f := f0) (fnext := f1) (hO0 z hz) i,
        hRecover 1 z hz (f := f1) (fnext := f2) (hO1 z hz) i⟩
    run_tac liftM (recordBoundary "SAME_ORIGINAL_SMOOTH_CFC_AND_FIRST_JETS")
    have hSecond (z : V) (hz : z ∈ U) (i j : Fin 4) :
        H i j z (f0 z,(f1 z,f2 z)) = fderiv ℝ (fun x => fderiv ℝ f0 x (d j)) z (d i) :=
      first_derivative_chain (D0 := D0) (D1 := D1) hU hD0
        (f0 := f0) (f1 := f1) (f2 := f2) hF0 hF1 hFirst z hz i j
    run_tac liftM (recordBoundary "LITERAL_SECOND_JET_FROM_SAME_FIRST_MAPS")
    exact ⟨hF0, hF1, hF2, fun z hz => ⟨hFirst z hz, hSecond z hz⟩⟩
  · intro Q hQ hQU
    exact compact_recovery_bound hQ hQU hD0 hD1 hH
  run_tac liftM (recordBoundary "SAME_ACTUAL_21_JET_SLOTS_AND_UNIFORM_BOUNDS")

run_cmd recordBoundary "DECLARATION_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets
