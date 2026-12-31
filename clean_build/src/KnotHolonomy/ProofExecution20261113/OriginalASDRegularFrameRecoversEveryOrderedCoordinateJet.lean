import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularCovariantJetsAreTheActualFiniteCoordinateOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1457:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_80c8ca0e9c2b_B1457_BOUNDARIES.log" .append fun out => do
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



private theorem det_smooth {U : Set V4} {G : V4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ContDiffOn ℝ ∞ (fun x => Matrix.det (G x)) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro p _
  exact contDiffOn_const.mul (contDiffOn_prod (fun i _ => h (p i) i))

private theorem inverse_entry_smooth {U : Set V4} {G : V4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hG : ∀ x ∈ U, Matrix.det (G x) ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ i j) U := by
  have hAdj : ContDiffOn ℝ ∞ (fun x => (Matrix.adjugate (G x)) i j) U := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth
    intro a c
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact h a c
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((det_smooth h).inv hG).mul hAdj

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

run_cmd recordBoundary "FIXED_RANK_MATRIX_RECOVERY"

section OrderedRecovery

private abbrev rank (n : ℕ) := CovariantSobolev.tensorRank 0 n

variable (W : ℕ → Type) [∀ k, NormedAddCommGroup (W k)] [∀ k, NormedSpace ℝ (W k)]

private abbrev slotSpace (n : ℕ) := (j : Fin (n+1)) → W (rank j.val)

private def dropSlots (n : ℕ) : slotSpace W (n+1) →L[ℝ] slotSpace W n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.castSucc

private def adjacentSlots (n : ℕ) (j : Fin (n+1)) :
    slotSpace W (n+1) →L[ℝ] W (rank j.val) × W (rank j.val + 1) :=
  (ContinuousLinearMap.proj j.castSucc).prod (ContinuousLinearMap.proj j.succ)

private def assembleSlots {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (n : ℕ) :
    ((j : Fin (n+1)) → X →L[ℝ] W (rank j.val)) →L[ℝ] X →L[ℝ] slotSpace W n :=
  let assemble : ((j : Fin (n+1)) → X →L[ℝ] W (rank j.val)) →ₗ[ℝ] X →L[ℝ] slotSpace W n :=
    { toFun := ContinuousLinearMap.pi
      map_add' := by
        intro f g
        apply ContinuousLinearMap.ext
        intro x
        funext i
        rfl
      map_smul' := by
        intro c f
        apply ContinuousLinearMap.ext
        intro x
        funext i
        rfl }
  assemble.mkContinuous 1 fun f => by
    change ‖ContinuousLinearMap.pi f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact ContinuousLinearMap.norm_pi_le_of_le (norm_le_pi_norm f) (norm_nonneg f)

variable (D : (k : ℕ) → Fin 4 → V4 → (W k × W (k+1)) →L[ℝ] W k)

private def slotDerivative (n : ℕ) (i : Fin 4) (z : V4) :
    slotSpace W (n+1) →L[ℝ] slotSpace W n :=
  assembleSlots W n fun j => (D (rank j.val) i z).comp (adjacentSlots W n j)

private theorem slotDerivative_smooth {U : Set V4}
    (hD : ∀ k i, ContDiffOn ℝ ∞ (D k i) U) (n : ℕ) (i : Fin 4) :
    ContDiffOn ℝ ∞ (slotDerivative W D n i) U :=
  (assembleSlots W n).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun j => (hD (rank j.val) i).clm_comp contDiffOn_const)

private def orderedRecovery : (n : ℕ) → (Fin n → Fin 4) → V4 → slotSpace W n →L[ℝ] W 0
  | 0, _, _ => ContinuousLinearMap.proj (0 : Fin 1)
  | n+1, word, z =>
    let L := orderedRecovery n (Fin.tail word)
    (L z).comp (slotDerivative W D n (word 0) z) +
      (fderiv ℝ L z (dir (word 0))).comp (dropSlots W n)

private theorem orderedRecovery_smooth {U : Set V4} (hU : IsOpen U)
    (hD : ∀ k i, ContDiffOn ℝ ∞ (D k i) U) :
    ∀ n i, ContDiffOn ℝ ∞ (orderedRecovery W D n i) U := by
  intro n
  induction n with
  | zero =>
    intro i
    exact contDiffOn_const
  | succ n ih =>
    intro i
    let L := orderedRecovery W D n (Fin.tail i)
    have hL : ContDiffOn ℝ ∞ L U := ih (Fin.tail i)
    have hLderiv : ContDiffOn ℝ ∞ (fun z => fderiv ℝ L z (dir (i 0))) U :=
      (hL.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    change ContDiffOn ℝ ∞ (fun z =>
      (L z).comp (slotDerivative W D n (i 0) z) +
        (fderiv ℝ L z (dir (i 0))).comp (dropSlots W n)) U
    exact (hL.clm_comp (slotDerivative_smooth W D hD n (i 0))).add
      (hLderiv.clm_comp contDiffOn_const)

private abbrev orderedDerivative (f : V4 → W 0) (is : List (Fin 4)) :=
  is.foldr (fun i (g : V4 → W 0) z => fderiv ℝ g z (dir i)) f

variable (op : (k : ℕ) → (V4 → W k) → V4 → W (k+1))

private def covariantSlots (f : V4 → W 0) (n : ℕ) : V4 → W (rank n) :=
  Nat.rec (motive := fun k => V4 → W (rank k)) f (fun k g => op (rank k) g) n

private theorem covariantSlots_smooth {U : Set V4}
    (hOp : ∀ k (f : V4 → W k), ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ (op k f) U)
    {f : V4 → W 0} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ n, ContDiffOn ℝ ∞ (covariantSlots W op f n) U
  | 0 => hf
  | n+1 => hOp (rank n) _ (covariantSlots_smooth hOp hf n)

private theorem orderedRecovery_value {U : Set V4} (hU : IsOpen U)
    (hL : ∀ n i, ContDiffOn ℝ ∞ (orderedRecovery W D n i) U)
    (hRecover : ∀ k i (f : V4 → W k), ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
      D k i z (f z, op k f z) = fderiv ℝ f z (dir i))
    (hOp : ∀ k (f : V4 → W k), ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ (op k f) U)
    {f : V4 → W 0} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ n (i : Fin n → Fin 4) z, z ∈ U →
      orderedRecovery W D n i z (fun j => covariantSlots W op f j.val z) =
        orderedDerivative W f (List.ofFn i) z := by
  let c := covariantSlots W op f
  have hc (k : ℕ) : ContDiffOn ℝ ∞ (c k) U := covariantSlots_smooth W op hOp hf k
  intro n
  induction n with
  | zero =>
    intro i z _hz
    change f z = orderedDerivative W f (List.ofFn i) z
    rw [List.ofFn_zero]
    rfl
  | succ n ih =>
    intro i z hz
    let L := orderedRecovery W D n (Fin.tail i)
    let p : V4 → slotSpace W n := fun x j => c j.val x
    let q : slotSpace W (n+1) := fun j => c j.val z
    let v := dir (i 0)
    have hN := hU.mem_nhds hz
    have hcD (k : ℕ) : DifferentiableAt ℝ (c k) z :=
      ((hc k).contDiffAt hN).differentiableAt (by simp)
    have hpD : DifferentiableAt ℝ p z := differentiableAt_pi.2 fun j => hcD j.val
    have hLD : DifferentiableAt ℝ L z :=
      ((hL n (Fin.tail i)).contDiffAt hN).differentiableAt (by simp)
    have hdrop : dropSlots W n q = p z := rfl
    have hblock : slotDerivative W D n (i 0) z q = fderiv ℝ p z v := by
      have hp : fderiv ℝ p z = ContinuousLinearMap.pi (fun j : Fin (n+1) =>
          fderiv ℝ (c j.val) z) := fderiv_pi (fun j => hcD j.val)
      rw [hp]
      funext j
      change D (rank j.val) (i 0) z (c j.val z, op (rank j.val) (c j.val) z) =
        fderiv ℝ (c j.val) z v
      exact hRecover (rank j.val) (i 0) (c j.val) (hc j.val) z hz
    have hEq : orderedDerivative W f (List.ofFn (Fin.tail i)) =ᶠ[𝓝 z]
        (fun x => L x (p x)) := by
      filter_upwards [hN] with x hx
      exact (ih (Fin.tail i) x hx).symm
    have hWord : List.ofFn i = i 0 :: List.ofFn (Fin.tail i) := List.ofFn_succ
    rw [hWord]
    change L z (slotDerivative W D n (i 0) z q) + (fderiv ℝ L z v) (dropSlots W n q) =
      fderiv ℝ (orderedDerivative W f (List.ofFn (Fin.tail i))) z v
    rw [hEq.fderiv_eq, hdrop, hblock, (hLD.hasFDerivAt.clm_apply hpD.hasFDerivAt).fderiv]
    rfl

private theorem orderedRecovery_bound {U : Set V4}
    (hL : ∀ n i, ContDiffOn ℝ ∞ (orderedRecovery W D n i) U)
    (n : ℕ) (Q : Set V4) (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    ∃ M > (0 : ℝ), ∀ (i : Fin n → Fin 4) (z : V4), z ∈ Q →
      ‖orderedRecovery W D n i z‖ ≤ M := by
  let size (z : V4) := ∑ i : Fin n → Fin 4, ‖orderedRecovery W D n i z‖
  have hs : ContinuousOn size Q :=
    continuousOn_finsetSum _ fun i _ => ((hL n i).continuousOn.mono hQU).norm
  obtain ⟨M, hM⟩ := (hQ.image_of_continuousOn hs).bddAbove
  refine ⟨max M 0 + 1, by positivity, ?_⟩
  intro i z hz
  calc
    _ ≤ size z := Finset.single_le_sum (fun j _ => norm_nonneg (orderedRecovery W D n j z))
      (Finset.mem_univ i)
    _ ≤ M := hM (mem_image_of_mem size hz)
    _ ≤ _ := (le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one)

end OrderedRecovery

run_cmd recordBoundary "ORDERED_SLOT_DERIVATION_AND_COMPACT_BOUND"

set_option linter.style.haveILetI false in
theorem the_same_original_regular_frame_recovers_all_ordered_reads_from_its_covariant_slots :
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
    let R := fun n => CovariantSobolev.tensorRank 0 n;
    let Slots := fun n : ℕ => (j : Fin (n+1)) → W (R j.val);
    let op := fun k => AdjointTensorLocalOperator.tensorOperator E J g Aref Dref a bF k;
    let cov := fun (f : V → W 0) (n : ℕ) =>
      Nat.rec (motive := fun k => V → W (R k)) f (fun k prev => op (R k) prev) n;
    let δ := fun (i : Fin 4) (f : V → W 0) x => fderiv ℝ f x (d i);
    let ord := fun (word : List (Fin 4)) (f : V → W 0) => word.foldr δ f;
    IsOpen U ∧ c a ∈ U ∧
    (∀ z ∈ U, (A z).det ≠ 0 ∧ AI z * A z = 1) ∧
    ∃ (D : (k : ℕ) → Fin 4 → V → (W k × W (k+1)) →L[ℝ] W k)
      (L : (n : ℕ) → (Fin n → Fin 4) → V → Slots n →L[ℝ] W 0),
      (∀ k i, ContDiffOn ℝ ∞ (D k i) U) ∧
      (∀ k i z, z ∈ U → ∀ y : W k × W (k+1), D k i z y = Recover k i z y) ∧
      (∀ (k : ℕ) (i : Fin 4) (f : V → W k), ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
        D k i z (f z, op k f z) = fderiv ℝ f z (d i)) ∧
      (∀ n i, ContDiffOn ℝ ∞ (L n i) U) ∧
      (∀ (n : ℕ) (i : Fin n → Fin 4) (f : V → W 0), ContDiffOn ℝ ∞ f U → ∀ z ∈ U,
        L n i z (fun j => cov f j.val z) = ord (List.ofFn i) f z) ∧
      ∀ (n : ℕ) (Q : Set V), IsCompact Q → Q ⊆ U →
        ∃ M > (0 : ℝ), ∀ (i : Fin n → Fin 4) (z : V), z ∈ Q → ‖L n i z‖ ≤ M := by
  classical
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
  letI : MeasurableSpace P := borel P
  intro E J g Aref Dref ad hGeom hw hwPos a V I Wd c U d bF A AI Zero Recover R Slots op cov δ ord
  obtain ⟨hU, hCenter, hInv, _⟩ :=
    OriginalASDOrdinaryChartRecoversItsActualFirstAndSecondJets.the_actual_regular_frame_recovers_the_same_first_and_second_coordinate_jets
      S hGeom hw hwPos a
  let r := ASDDomains.coefficientDimension
  have hRows (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => A z i j) U :=
    (ChartSmoothMetricFrame.frameCoeff_entry_smooth g a i j).mono (fun _ hx => hx.1)
  have hSmoothAI (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => AI z i j) U :=
    inverse_entry_smooth hRows (fun z hz => (hInv z hz).1) i j
  have hZero (k : ℕ) (γ : Ix r (k+1)) (β : Ix r k) :
      ContDiffOn ℝ ∞ (fun z => Zero k z γ β) U :=
    AdjointTensorLocalOperator.zeroOrderMatrix_contDiffOn E J g Aref Dref a bF k γ β
  let D (k : ℕ) := recovery r k AI (Zero k)
  have hD (k : ℕ) (i : Fin 4) : ContDiffOn ℝ ∞ (D k i) U :=
    recovery_smooth r k hSmoothAI (hZero k) i
  have hFirst (k : ℕ) (i : Fin 4) (f : V → Wd k) (_hf : ContDiffOn ℝ ∞ f U)
      (z : V) (hz : z ∈ U) : D k i z (f z, op k f z) = fderiv ℝ f z (d i) := by
    apply recover_actual_first_derivative r k A AI (Zero k) z (hInv z hz).2 f (op k f) _ i
    have hLeading (j : Fin 4) : leadingMatrix r k (A z) j =
        AdjointTensorLocalOperator.principalMatrix G g a r k j z := by
      funext γ β
      rw [AdjointTensorLocalOperator.principalMatrix_full_value]
      by_cases hp : β = (Fin.tail γ.1, γ.2)
      · simp only [leadingMatrix, hp, if_true]
        rfl
      · simp only [leadingMatrix, hp, if_false]
    have hEq := congrFun (congrFun
      (AdjointTensorLocalOperator.tensorOperator_full_value E J g Aref Dref a bF k) f) z
    calc
      _ = (∑ j : Fin 4, WithLp.toLp 2
          ((AdjointTensorLocalOperator.principalMatrix G g a r k j z).mulVec
            (fderiv ℝ f z (dir j)).ofLp)) + WithLp.toLp 2 ((Zero k z).mulVec (f z).ofLp) := by
        apply congrArg (fun a : Wd (k+1) => a + WithLp.toLp 2 ((Zero k z).mulVec (f z).ofLp))
        exact Finset.sum_congr rfl fun j _ =>
          congrArg (fun M => WithLp.toLp 2 (M.mulVec (fderiv ℝ f z (dir j)).ofLp)) (hLeading j)
      _ = _ := by simpa only [EuclideanSpace.basisFun_apply, dir] using hEq.symm
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_INVERSE_OPERATOR_ALL_RANKS")
  have hOp (k : ℕ) (f : V → Wd k) (hf : ContDiffOn ℝ ∞ f U) :
      ContDiffOn ℝ ∞ (op k f) U := by
    let B (i : Fin 4) (z : V) : Matrix (Ix r (k+1)) (Ix r k) ℝ :=
      AdjointTensorLocalOperator.principalMatrix G g a r k i z
    have hB (i : Fin 4) : ContDiffOn ℝ ∞ (fun z => matrixLift (B i z)) U :=
      matrixLift_smooth (AdjointTensorLocalOperator.principalMatrix_contDiffOn E J g a r k i)
    have hDeriv (i : Fin 4) :
        ContDiffOn ℝ ∞ (fun z => fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i)) U :=
      (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    have hSum : ContDiffOn ℝ ∞ (fun z => (∑ i : Fin 4,
        matrixLift (B i z) (fderiv ℝ f z (EuclideanSpace.basisFun (Fin 4) ℝ i))) +
          matrixLift (Zero k z) (f z)) U :=
      (ContDiffOn.sum fun i _ => (hB i).clm_apply (hDeriv i)).add
        ((matrixLift_smooth (hZero k)).clm_apply hf)
    exact hSum
  let L := orderedRecovery Wd D
  have hL := orderedRecovery_smooth Wd D hU hD
  refine ⟨hU, hCenter, hInv, D, L, hD, ?_, hFirst, hL, ?_, orderedRecovery_bound Wd D hL⟩
  · intro k i z _hz y
    exact recovery_apply r k AI (Zero k) i z y
  · intro n i f hf z hz
    exact orderedRecovery_value Wd D op hU hL hFirst hOp hf n i z hz

run_cmd recordBoundary "SAME_PHYSICAL_REGULAR_CHART_ALL_ORDERS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularFrameRecoversEveryOrderedCoordinateJet
