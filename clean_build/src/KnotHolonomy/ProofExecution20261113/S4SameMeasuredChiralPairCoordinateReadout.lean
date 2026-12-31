import KnotHolonomy.ProofExecution20261113.S4ActualChosenL2EncodingAndRawArithmetic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Set Filter MeasureTheory Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open scoped _root_.Topology InnerProductSpace

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.S4SameMeasuredChiralPairCoordinateReadout


private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B580:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_52272b2446dc_B580_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B580" then
    IO.FS.withFile "B580_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private def coordinatePair (n : ℕ) :
    WithLp 2 (EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n+n)) :=
  ((PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℂ) 2 (fun _ : Fin n ⊕ Fin n => ℂ)).symm).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ finSumFinEquiv)

private theorem coordinatePair_first (n : ℕ) (x y : EuclideanSpace ℂ (Fin n))
    (i : Fin n) :
    coordinatePair n (WithLp.toLp 2 (x,y)) (Fin.castAdd n i) = x i := by
  let split := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℂ) 2 (fun _ : Fin n ⊕ Fin n => ℂ)
  change split.symm (WithLp.toLp 2 (x,y)) (finSumFinEquiv.symm (Fin.castAdd n i)) = x i
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

private theorem coordinatePair_second (n : ℕ) (x y : EuclideanSpace ℂ (Fin n))
    (i : Fin n) :
    coordinatePair n (WithLp.toLp 2 (x,y)) (Fin.natAdd n i) = y i := by
  let split := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℂ) 2 (fun _ : Fin n ⊕ Fin n => ℂ)
  change split.symm (WithLp.toLp 2 (x,y)) (finSumFinEquiv.symm (Fin.natAdd n i)) = y i
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

run_cmd recordBoundary "EXACT_FIN_SUM_HALF_COORDINATES"

private theorem measuredPair
    {α X Y C F : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (A : X →ₗᵢ[ℂ] Lp C 2 μ) (B : Y →ₗᵢ[ℂ] Lp C 2 μ)
    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) :
    ∃ J : WithLp 2 (X × Y) →ₗᵢ[ℂ] Lp F 2 μ,
      ∀ x, (fun p => J x p) =ᵐ[μ]
        fun p => Xi (WithLp.toLp 2 (A (WithLp.ofLp x).1 p, B (WithLp.ofLp x).2 p)) := by
  let pack : (C × C) ≃L[ℂ] WithLp 2 (C × C) :=
    (WithLp.prodContinuousLinearEquiv 2 ℂ C C).symm
  let left : C →L[ℂ] F := Xi.toLinearIsometry.toContinuousLinearMap.comp
    (pack.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ C C))
  let right : C →L[ℂ] F := Xi.toLinearIsometry.toContinuousLinearMap.comp
    (pack.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ C C))
  let fst : WithLp 2 (X × Y) →L[ℂ] X := WithLp.fstL 2 ℂ X Y
  let snd : WithLp 2 (X × Y) →L[ℂ] Y := WithLp.sndL 2 ℂ X Y
  let T : WithLp 2 (X × Y) →ₗ[ℂ] Lp F 2 μ :=
    (left.compLpₗ 2 μ).comp (A.toLinearMap.comp fst.toLinearMap) +
    (right.compLpₗ 2 μ).comp (B.toLinearMap.comp snd.toLinearMap)
  have hT (x : WithLp 2 (X × Y)) : (fun p => T x p) =ᵐ[μ]
      fun p => Xi (WithLp.toLp 2 (A (WithLp.ofLp x).1 p, B (WithLp.ofLp x).2 p)) := by
    let a := A (WithLp.ofLp x).1
    let b := B (WithLp.ofLp x).2
    change (fun p => ((left.compLp a) + (right.compLp b)) p) =ᵐ[μ]
      fun p => Xi (WithLp.toLp 2 (a p, b p))
    filter_upwards [Lp.coeFn_add (left.compLp a) (right.compLp b),
      left.coeFn_compLp a, right.coeFn_compLp b] with p hadd ha hb
    rw [show ((left.compLp a) + (right.compLp b)) p =
        (left.compLp a) p + (right.compLp b) p from hadd, ha, hb]
    change Xi (WithLp.toLp 2 (a p,0)) + Xi (WithLp.toLp 2 (0,b p)) =
      Xi (WithLp.toLp 2 (a p,b p))
    rw [← Xi.map_add, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  have hInner (x y : WithLp 2 (X × Y)) : inner ℂ (T x) (T y) = inner ℂ x y := by
    let a := A (WithLp.ofLp x).1
    let a' := A (WithLp.ofLp y).1
    let b := B (WithLp.ofLp x).2
    let b' := B (WithLp.ofLp y).2
    have hInt : inner ℂ (T x) (T y) = ∫ p, (inner ℂ (a p) (a' p) + inner ℂ (b p) (b' p)) ∂μ := by
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hT x, hT y] with p hx hy
      rw [hx, hy, Xi.inner_map_map, WithLp.prod_inner_apply]
    rw [hInt, integral_add (MeasureTheory.L2.integrable_inner a a')
      (MeasureTheory.L2.integrable_inner b b')]
    change (∫ p, inner ℂ (a p) (a' p) ∂μ) + (∫ p, inner ℂ (b p) (b' p) ∂μ) = _
    rw [← MeasureTheory.L2.inner_def, ← MeasureTheory.L2.inner_def]
    exact congrArg₂ (· + ·) (A.inner_map_map _ _) (B.inner_map_map _ _)
  exact ⟨T.isometryOfInner hInner, hT⟩

run_cmd recordBoundary "EXACT_MEASURED_PAIR_INNER_AND_READOUT"

set_option linter.unusedTactic false in
theorem same_native_chiral_pair_has_exact_measured_coordinate_readout.{u} :
let S4 := S4StereographicMetric.S4;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
let μ := S4RoundVolume.roundVolume;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  let VP := TwistedPlus E;
  let VM := TwistedMinus E;
  let RP := S4NativeRoundL2Quotient.RoundL2Raw VP;
  let RM := S4NativeRoundL2Quotient.RoundL2Raw VM;
  let SP := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VP);
  let SM := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VM);
  let qP := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VP);
  let qM := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VM);
  ∀ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
    letI : NormedAddCommGroup SP := gSP;
    letI : NormedAddCommGroup SM := gSM;
    letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace;
    letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace;
    ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
      letI : InnerProductSpace ℂ SP := iSP;
      letI : InnerProductSpace ℂ SM := iSM;
      ∀ (n : ℕ),
        let C := EuclideanSpace ℂ (Fin n);
        let F := EuclideanSpace ℂ (Fin (n+n));
        let H := WithLp 2 (SP × SM);
        ∀ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
          (encP : SP → Lp C 2 μ) (encM : SM → Lp C 2 μ),
          (∀ s : RP, (fun p : S4 => encP (qP s) p) =ᵐ[μ] fun p : S4 => IP p (s.1 p)) →
          (∀ s : RM, (fun p : S4 => encM (qM s) p) =ᵐ[μ] fun p : S4 => IM p (s.1 p)) →
          (∀ s t : RP, inner ℂ (qP s) (qP t) = ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
          (∀ s t : RM, inner ℂ (qM s) (qM t) = ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
          ∃ (LP : SP →ₗᵢ[ℂ] Lp C 2 μ) (LM : SM →ₗᵢ[ℂ] Lp C 2 μ)
            (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (J : H →ₗᵢ[ℂ] Lp F 2 μ),
            (∀ x, LP x = encP x) ∧ (∀ x, LM x = encM x) ∧
            (∀ (x y : C) (i : Fin n), Xi (WithLp.toLp 2 (x,y)) (Fin.castAdd n i) = x i) ∧
            (∀ (x y : C) (i : Fin n), Xi (WithLp.toLp 2 (x,y)) (Fin.natAdd n i) = y i) ∧
            (∀ x : H, (fun p : S4 => J x p) =ᵐ[μ]
              fun p : S4 => Xi (WithLp.toLp 2 (LP (WithLp.ofLp x).1 p, LM (WithLp.ofLp x).2 p))) ∧
            (∀ (s : RP) (t : RM), (fun p : S4 => J (WithLp.toLp 2 (qP s, qM t) : H) p) =ᵐ[μ]
              fun p : S4 => Xi (WithLp.toLp 2 (IP p (s.1 p), IM p (t.1 p)))) ∧
            (∀ s t : RP, ∃ r : RP, qP r = qP s + qP t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) ∧
            (∀ (a : ℂ) (s : RP), ∃ r : RP, qP r = a • qP s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) ∧
            (∀ s t : RM, ∃ r : RM, qM r = qM s + qM t ∧ ∀ᵐ p ∂μ, r.1 p = s.1 p + t.1 p) ∧
            (∀ (a : ℂ) (s : RM), ∃ r : RM, qM r = a • qM s ∧ ∀ᵐ p ∂μ, r.1 p = a • s.1 p) := by

  intro S4 μ E VP VM RP RM SP SM qP qM gSP gSM
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : NormedAddCommGroup SP := gSP
  letI : NormedAddCommGroup SM := gSM
  letI : TopologicalSpace SP := gSP.toMetricSpace.toUniformSpace.toTopologicalSpace
  letI : TopologicalSpace SM := gSM.toMetricSpace.toUniformSpace.toTopologicalSpace
  intro iSP iSM
  letI : InnerProductSpace ℂ SP := iSP
  letI : InnerProductSpace ℂ SM := iSM
  intro n C F H IP IM encP encM hReadP hReadM hInnerP hInnerM
  obtain ⟨LP, hLP, _, hAddP, hSmulP⟩ :=
    S4ActualChosenL2EncodingAndRawArithmetic.original_same_chosen_native_hilbert_encoding_has_exact_raw_arithmetic
      VP gSP n IP encP hReadP hInnerP
  obtain ⟨LM, hLM, _, hAddM, hSmulM⟩ :=
    S4ActualChosenL2EncodingAndRawArithmetic.original_same_chosen_native_hilbert_encoding_has_exact_raw_arithmetic
      VM gSM n IM encM hReadM hInnerM
  run_tac do
    liftM (recordBoundary "SAME_NATIVE_QUOTIENT_AND_RAW_ARITHMETIC")
  let Xi := coordinatePair n
  obtain ⟨J, hJ⟩ := measuredPair μ LP LM Xi
  refine ⟨LP, LM, Xi, J, hLP, hLM, coordinatePair_first n, coordinatePair_second n,
    hJ, ?_, hAddP, hSmulP, hAddM, hSmulM⟩
  intro s t
  filter_upwards [hJ (WithLp.toLp 2 (qP s,qM t)), hReadP s, hReadM t] with p hj hp hm
  change J (WithLp.toLp 2 (qP s,qM t)) p =
    Xi (WithLp.toLp 2 (IP p (s.1 p), IM p (t.1 p)))
  change J (WithLp.toLp 2 (qP s,qM t)) p =
    Xi (WithLp.toLp 2 (LP (qP s) p, LM (qM t) p)) at hj
  rw [hj, hLP (qP s), hLM (qM t), show encP (qP s) p = IP p (s.1 p) from hp,
    show encM (qM t) p = IM p (t.1 p) from hm]

run_cmd recordBoundary "ACTUAL_ORIGINAL_PAIR_RAW_READOUT"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameMeasuredChiralPairCoordinateReadout
