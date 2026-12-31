import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4SameMeasuredChiralPairCoordinateReadout
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.ProdL2

noncomputable section
open Set Filter MeasureTheory Bundle KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle Module Manifold KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
open scoped _root_.Topology InnerProductSpace ContDiff Manifold TensorProduct MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 60000
set_option debug.skipKernelTC false
set_option linter.style.haveILetI false

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameNativeChiralSpectralOrthogonalReadout
universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B603:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a7339641d1db_B603_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B603" then
    IO.FS.withFile "B603_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "BEGIN"

private theorem contractive_idempotent_symmetric
    {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℂ C]
    (P : C →L[ℂ] C) (hContractive : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hIdempotent : ∀ x, P (P x) = P x) (x y : C) :
    inner ℂ (P x) y = inner ℂ x (P y) := by
  let K := LinearMap.ker P.toLinearMap
  have hResidual (z : C) : z - P z ∈ K := by
    change P (z - P z) = 0
    rw [map_sub, hIdempotent z, sub_self]
  have hOrthogonal (z w : C) (hw : w ∈ K) : inner ℂ (P z) w = 0 := by
    have hLowerBound : BddBelow (Set.range (fun w : K => ‖P z - (w : C)‖)) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact norm_nonneg _
    have hMinimum : ‖P z - (0 : C)‖ = ⨅ w : K, ‖P z - (w : C)‖ := by
      refine le_antisymm (le_ciInf ?_) (ciInf_le hLowerBound ⟨0, K.zero_mem⟩)
      intro v
      have hv : P (v : C) = 0 := v.property
      have h := hContractive (P z - (v : C))
      rw [map_sub, hIdempotent z, hv, sub_zero] at h
      simpa only [sub_zero] using h
    have h := (K.norm_eq_iInf_iff_inner_eq_zero (u := P z) (v := (0 : C))
      K.zero_mem).1 hMinimum w hw
    simpa only [sub_zero] using h
  have hRight : inner ℂ (P x) (y - P y) = 0 :=
    hOrthogonal x (y - P y) (hResidual y)
  have hLeft : inner ℂ (x - P x) (P y) = 0 :=
    inner_eq_zero_symm.mp (hOrthogonal y (x - P x) (hResidual x))
  rw [inner_sub_right, sub_eq_zero] at hRight
  rw [inner_sub_left, sub_eq_zero] at hLeft
  exact hRight.trans hLeft.symm

private def pairedProjection
    {C F : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (P Q : C →L[ℂ] C) : F →L[ℂ] F :=
  let split := WithLp.prodContinuousLinearEquiv 2 ℂ C C
  Xi.toLinearIsometry.toContinuousLinearMap.comp
    (split.symm.toContinuousLinearMap.comp
      ((P.prodMap Q).comp (split.toContinuousLinearMap.comp
        Xi.symm.toLinearIsometry.toContinuousLinearMap)))

private theorem pairedProjection_apply
    {C F : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (P Q : C →L[ℂ] C) (x y : C) :
    pairedProjection Xi P Q (Xi (WithLp.toLp 2 (x, y))) =
      Xi (WithLp.toLp 2 (P x, Q y)) := by
  change Xi (WithLp.toLp 2
    (P (WithLp.ofLp (Xi.symm (Xi (WithLp.toLp 2 (x, y))))).1,
      Q (WithLp.ofLp (Xi.symm (Xi (WithLp.toLp 2 (x, y))))).2)) = _
  rw [Xi.symm_apply_apply]

private theorem exists_paired_coordinates
    {C F : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (y : F) :
    ∃ p q : C, Xi (WithLp.toLp 2 (p, q)) = y := by
  refine ⟨(WithLp.ofLp (Xi.symm y)).1, (WithLp.ofLp (Xi.symm y)).2, ?_⟩
  exact Xi.apply_symm_apply y

run_cmd recordBoundary "POINTWISE_ORTHOGONAL_BLOCK_LEMMAS_READY"

set_option linter.unusedTactic false in
theorem same_native_chiral_quotients_have_orthogonal_pointwise_spectral_readout :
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
      (∀ s t : RP, inner ℂ (qP s) (qP t) = ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
      (∀ s t : RM, inner ℂ (qM s) (qM t) = ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) →
      ∃ n : ℕ,
        let C := EuclideanSpace ℂ (Fin n);
        let F := EuclideanSpace ℂ (Fin (n+n));
        let H := WithLp 2 (SP × SM);
        ∃ (IP : (p : S4) → VP p →ₗᵢ[ℂ] C) (IM : (p : S4) → VM p →ₗᵢ[ℂ] C)
          (JP : (p : S4) → C →ₗ[ℂ] VP p) (JM : (p : S4) → C →ₗ[ℂ] VM p)
          (PP PM : S4 → C →L[ℂ] C) (cP : Continuous PP)
          (bP : ∀ p y, ‖PP p y‖ ≤ ‖y‖) (cM : Continuous PM)
          (bM : ∀ p y, ‖PM p y‖ ≤ ‖y‖),
          let QP := roundL2FieldOperator n PP cP bP;
          let QM := roundL2FieldOperator n PM cM bM;
          let UP := LinearMap.range QP.toLinearMap;
          let UM := LinearMap.range QM.toLinearMap;
          ∃ (eP : SP ≃ UP) (eM : SM ≃ UM),
            let encP : SP → Lp C 2 μ := fun s => (eP s).1;
            let encM : SM → Lp C 2 μ := fun s => (eM s).1;
            ∃ (LP : SP →ₗᵢ[ℂ] Lp C 2 μ) (LM : SM →ₗᵢ[ℂ] Lp C 2 μ)
              (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (J : H →ₗᵢ[ℂ] Lp F 2 μ)
              (P : S4 → F →L[ℂ] F),
              (∀ p (z : VP p), JP p (IP p z) = z) ∧
              (∀ p (z : VM p), JM p (IM p z) = z) ∧
              (∀ p y, PP p y = IP p (JP p y)) ∧
              (∀ p y, PM p y = IM p (JM p y)) ∧
              ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
                (fun q : Bundle.TotalSpace TensorModel VP => IP q.proj q.snd) ∧
              ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, C) ∞
                (fun q : Bundle.TotalSpace TensorModel VM => IM q.proj q.snd) ∧
              ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JP y.1 y.2)) ∧
              ContMDiff ((𝓡 4).prod 𝓘(ℝ, C)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (JM y.1 y.2)) ∧
              (∀ s : RP, (fun p : S4 => encP (qP s) p) =ᵐ[μ] fun p : S4 => IP p (s.1 p)) ∧
              (∀ s : RM, (fun p : S4 => encM (qM s) p) =ᵐ[μ] fun p : S4 => IM p (s.1 p)) ∧
              (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) = Xi (WithLp.toLp 2 (PP p y,PM p z))) ∧
              (∀ p (y z : F), inner ℂ (P p y) z = inner ℂ y (P p z)) ∧
              (∀ p (y : F), P p (P p y) = P p y) ∧
              (∀ p (s : VP p) (t : VM p),
                P p (Xi (WithLp.toLp 2 (IP p s,IM p t))) = Xi (WithLp.toLp 2 (IP p s,IM p t))) ∧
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
  intro hInnerP hInnerM
  obtain ⟨n, IP, JP, IM, JM, PP, PM, cP, bP, cM, bM, eP, eM, hGeo⟩ :=
    S4NativeRoundL2Quotient.exists_native_roundL2_quotient E
  obtain ⟨_, hLeftP, hValueP, hSmoothIP, hSmoothJP, hReadP, _, _, _,
    _, hLeftM, hValueM, hSmoothIM, hSmoothJM, hReadM, _, _, _⟩ := hGeo
  let C := EuclideanSpace ℂ (Fin n)
  let F := EuclideanSpace ℂ (Fin (n+n))
  let encP (s : SP) : Lp C 2 μ := (eP s).1
  let encM (s : SM) : Lp C 2 μ := (eM s).1
  obtain ⟨LP, LM, Xi, J, hLP, hLM, hFirst, hSecond, hJ, hJRaw,
    hAddP, hSmulP, hAddM, hSmulM⟩ :=
    S4SameMeasuredChiralPairCoordinateReadout.same_native_chiral_pair_has_exact_measured_coordinate_readout
      E gSP gSM iSP iSM n IP IM encP encM hReadP hReadM hInnerP hInnerM
  run_tac do
    liftM (recordBoundary "SAME_NATIVE_B234_B580_WITNESSES_READY")
  have hFixP (p : S4) (z : VP p) : PP p (IP p z) = IP p z := by
    rw [hValueP p, hLeftP p]
  have hFixM (p : S4) (z : VM p) : PM p (IM p z) = IM p z := by
    rw [hValueM p, hLeftM p]
  have hIdemP (p : S4) (z : C) : PP p (PP p z) = PP p z := by
    rw [hValueP p z]
    exact hFixP p (JP p z)
  have hIdemM (p : S4) (z : C) : PM p (PM p z) = PM p z := by
    rw [hValueM p z]
    exact hFixM p (JM p z)
  let P (p : S4) : F →L[ℂ] F := pairedProjection Xi (PP p) (PM p)
  have hApply (p : S4) (y z : C) :
      P p (Xi (WithLp.toLp 2 (y,z))) = Xi (WithLp.toLp 2 (PP p y,PM p z)) :=
    pairedProjection_apply Xi (PP p) (PM p) y z
  have hSymmetric (p : S4) (y z : F) : inner ℂ (P p y) z = inner ℂ y (P p z) := by
    obtain ⟨y₁, y₂, rfl⟩ := exists_paired_coordinates Xi y
    obtain ⟨z₁, z₂, rfl⟩ := exists_paired_coordinates Xi z
    simp only [hApply, Xi.inner_map_map]
    change inner ℂ (PP p y₁) z₁ + inner ℂ (PM p y₂) z₂ =
      inner ℂ y₁ (PP p z₁) + inner ℂ y₂ (PM p z₂)
    rw [contractive_idempotent_symmetric (PP p) (bP p) (hIdemP p),
      contractive_idempotent_symmetric (PM p) (bM p) (hIdemM p)]
  have hIdempotent (p : S4) (y : F) : P p (P p y) = P p y := by
    obtain ⟨y₁, y₂, rfl⟩ := exists_paired_coordinates Xi y
    simp only [hApply, hIdemP, hIdemM]
  have hFixed (p : S4) (s : VP p) (t : VM p) :
      P p (Xi (WithLp.toLp 2 (IP p s,IM p t))) = Xi (WithLp.toLp 2 (IP p s,IM p t)) := by
    simp only [hApply, hFixP, hFixM]
  exact ⟨n, IP, IM, JP, JM, PP, PM, cP, bP, cM, bM, eP, eM, LP, LM, Xi, J, P,
    hLeftP, hLeftM, hValueP, hValueM, hSmoothIP, hSmoothIM, hSmoothJP, hSmoothJM,
    hReadP, hReadM, hApply, hSymmetric, hIdempotent, hFixed,
    hLP, hLM, hFirst, hSecond, hJ, hJRaw, hAddP, hSmulP, hAddM, hSmulM⟩

run_cmd recordBoundary "SAME_ORTHOGONAL_POINTWISE_AND_QUOTIENT_READOUT_READY"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameNativeChiralSpectralOrthogonalReadout
