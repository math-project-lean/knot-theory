import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4OriginalRotationPreservesRoundMeasure
import KnotHolonomy.ProofExecution20261113.S4OriginalTwistedDeckActionSmoothTotal
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open Set Filter MeasureTheory Function Bundle Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate MeasureTheory

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8192
set_option maxHeartbeats 1450000

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal


open scoped _root_.Topology

private def b581Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B581:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_17daad851ac9_B581_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B581" then
    IO.FS.withFile "B581_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd b581Boundary "BEGIN"

namespace KnotHolonomy.ProofExecution20261113.S4SameChiralDeckCoordinateHeatAction

private theorem continuous_of_basis_readouts
    {X W Z ι : Type*} [TopologicalSpace X] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z] [Fintype ι]
    (b : Basis ι ℂ W) (A : X → W →L[ℂ] Z)
    (hA : ∀ i, Continuous (fun p => A p (b i))) : Continuous A := by
  classical
  let coord (i : ι) : W →L[ℂ] ℂ := (b.coord i).toContinuousLinearMap
  let part (i : ι) : Z →L[ℂ] (W →L[ℂ] Z) :=
    ContinuousLinearMap.smulRightL ℂ W Z (coord i)
  have hSum : A = fun p => ∑ i : ι, part i (A p (b i)) := by
    funext p
    ext z
    calc
      A p z = A p (∑ i : ι, b.repr z i • b i) := congrArg (A p) (b.sum_repr z).symm
      _ = _ := by
        simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, part,
          ContinuousLinearMap.smulRightL_apply_apply]
        rfl
  rw [hSum]
  exact continuous_finsetSum _ fun i _ => (part i).continuous.comp (hA i)

run_cmd b581Boundary "FINITE_BASIS_CLM_CONTINUITY"

theorem original_chiral_deck_action_has_continuous_finite_heat_readout.{u} :
letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
let S4 := S4StereographicMetric.S4;
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (θ : ℝ),
  letI := (plusRealPrebundle E).totalSpaceTopology;
  letI := (minusRealPrebundle E).totalSpaceTopology;
  letI := (plusRealPrebundle E).toFiberBundle;
  letI := (minusRealPrebundle E).toFiberBundle;
  letI := (plusRealPrebundle E).toVectorBundle;
  letI := (minusRealPrebundle E).toVectorBundle;
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
  let R := RoundS4CyclicGeometry.sphereRotate θ;
  let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ);
  let Fund := ASDSectors.SU2Model;
  let VP := TwistedPlus E;
  let VM := TwistedMinus E;
  ∀ (d : ∀ p : S4, E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
    (P : ∀ p : S4, VP p ≃ₗᵢ[ℂ] VP (R p))
    (M : ∀ p : S4, VM p ≃ₗᵢ[ℂ] VM (R p)),
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,Fund)) ((𝓡 4).prod 𝓘(ℝ,Fund)) ∞
      (fun z : Bundle.TotalSpace Fund E.Fiber =>
        Bundle.TotalSpace.mk' Fund (R z.proj) (d z.proj z.snd)) →
    (∀ (p : S4) (z : NativePlus p) (x : E.Fiber p),
      P p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) →
    (∀ (p : S4) (z : NativeMinus p) (x : E.Fiber p),
      M p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) →
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    let μ := S4RoundVolume.roundVolume;
    let RP := S4NativeRoundL2Quotient.RoundL2Raw VP;
    let RM := S4NativeRoundL2Quotient.RoundL2Raw VM;
    let SP := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VP);
    let SM := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VM);
    let qP := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VP);
    let qM := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VM);
    ∀ (gSP : NormedAddCommGroup SP) (gSM : NormedAddCommGroup SM),
      letI : NormedAddCommGroup SP := gSP;
      letI : NormedAddCommGroup SM := gSM;
      ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
        letI : InnerProductSpace ℂ SP := iSP;
        letI : InnerProductSpace ℂ SM := iSM;
        ∀ (n : ℕ),
          let C := EuclideanSpace ℂ (Fin n);
          let V := EuclideanSpace ℂ (Fin (n+n));
          let H := WithLp 2 (SP × SM);
          ∀ (IP : ∀ p : S4, VP p →ₗᵢ[ℂ] C) (IM : ∀ p : S4, VM p →ₗᵢ[ℂ] C)
            (XP : ∀ p : S4, C →ₗ[ℂ] VP p) (XM : ∀ p : S4, C →ₗ[ℂ] VM p)
            (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] V) (J : H →ₗᵢ[ℂ] Lp V 2 μ),
            (∀ p z, XP p (IP p z) = z) →
            (∀ p z, XM p (IM p z) = z) →
            Continuous (fun z : Bundle.TotalSpace TensorModel VP => IP z.proj z.snd) →
            Continuous (fun z : Bundle.TotalSpace TensorModel VM => IM z.proj z.snd) →
            Continuous (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (XP y.1 y.2)) →
            Continuous (fun y : S4 × C => Bundle.TotalSpace.mk' TensorModel y.1 (XM y.1 y.2)) →
            (∀ (s : RP) (t : RM), (fun p : S4 => J (WithLp.toLp 2 (qP s, qM t) : H) p) =ᵐ[μ]
              fun p : S4 => Xi (WithLp.toLp 2 (IP p (s.1 p), IM p (t.1 p)))) →
            (∀ (a : ℂ) (s : RM), ∃ s' : RM, qM s' = a • qM s ∧ ∀ᵐ p ∂μ, s'.1 p = a • s.1 p) →
            ∀ (UP : SP ≃ₗᵢ[ℂ] SP) (UM : SM ≃ₗᵢ[ℂ] SM),
              (∀ s : RP, ∃ t : RP, UP (qP s) = qP t ∧ ∀ p : S4, t.1 (R p) = P p (s.1 p)) →
              (∀ s : RM, ∃ t : RM, UM (qM s) = qM t ∧ ∀ p : S4, t.1 (R p) = M p (s.1 p)) →
              ∀ (a : ℂ) (B : H →L[ℂ] H),
                (∀ x : H, WithLp.ofLp (B x) = (UP (WithLp.ofLp x).1, a • UM (WithLp.ofLp x).2)) →
                ∃ T : S4 → V →L[ℂ] V,
                  Continuous R ∧ Continuous Rinv ∧ (∀ p, Rinv (R p) = p) ∧ MeasurePreserving R μ μ ∧
                  Continuous T ∧
                  (∀ (p : S4) (y z : C),
                    T (R p) (Xi (WithLp.toLp 2 (y,z))) =
                    Xi (WithLp.toLp 2
                      (IP (R p) (P p (XP p y)), a • IM (R p) (M p (XM p z))))) ∧
                  (∀ x : H, (fun p : S4 => J (B x) p) =ᵐ[μ]
                    fun p : S4 => T p (J x (Rinv p)))
 := by
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  dsimp only
  intro E θ
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro d P M hd hP hM
  let S4 := S4StereographicMetric.S4
  let R := RoundS4CyclicGeometry.sphereRotate θ
  let Rinv := RoundS4CyclicGeometry.sphereRotate (-θ)
  let VP := TwistedPlus E
  let VM := TwistedMinus E
  let _ : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let μ := S4RoundVolume.roundVolume
  let SP := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VP)
  let SM := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VM)
  let qP := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VP)
  let qM := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VM)
  intro gSP gSM
  let _ : NormedAddCommGroup SP := gSP
  let _ : NormedAddCommGroup SM := gSM
  intro iSP iSM
  let _ : InnerProductSpace ℂ SP := iSP
  let _ : InnerProductSpace ℂ SM := iSM
  intro n IP IM XP XM Xi J hXP hXM hIPCont hIMCont hXPCont hXMCont hJ hSmul
    UP UM hUP hUM a B hB
  let C := EuclideanSpace ℂ (Fin n)
  let V := EuclideanSpace ℂ (Fin (n+n))
  let H := WithLp 2 (SP × SM)
  let dLinear (p : S4) := (d p).toLinearIsometry.toContinuousLinearMap
  have hTotalP : Continuous (fun q : Bundle.TotalSpace TensorModel VP =>
      Bundle.TotalSpace.mk' TensorModel (R q.proj) (P q.proj q.snd)) :=
    (S4OriginalTwistedDeckActionSmoothTotal.original_plus_fiber_action_smooth_and_continuous_on_same_total
      E θ dLinear (fun p => (P p).toLinearEquiv.toLinearMap) hd hP).2
  have hTotalM : Continuous (fun q : Bundle.TotalSpace TensorModel VM =>
      Bundle.TotalSpace.mk' TensorModel (R q.proj) (M q.proj q.snd)) :=
    (S4OriginalTwistedDeckActionSmoothTotal.original_minus_fiber_action_smooth_and_continuous_on_same_total
      E θ dLinear (fun p => (M p).toLinearEquiv.toLinearMap) hd hM).2
  have hLeft (p : S4) : Rinv (R p) = p := by
    change RoundS4CyclicGeometry.sphereRotate (-θ) (RoundS4CyclicGeometry.sphereRotate θ p) = p
    rw [RoundS4CyclicGeometry.sphereRotate_add, neg_add_cancel, RoundS4CyclicGeometry.sphereRotate_zero]
  have hRight (p : S4) : R (Rinv p) = p := by
    change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
    rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero]
  obtain ⟨_, _, _, _, _, hMeasure⟩ :=
    S4OriginalRotationPreservesRoundMeasure.original_sphere_rotation_preserves_exact_round_volume θ
  obtain ⟨_, _, _, _, _, hMeasureInv⟩ :=
    S4OriginalRotationPreservesRoundMeasure.original_sphere_rotation_preserves_exact_round_volume (-θ)
  have hR : Continuous R := (RoundS4CyclicGeometry.sphereRotate_smooth θ).continuous
  have hRinv : Continuous Rinv := (RoundS4CyclicGeometry.sphereRotate_smooth (-θ)).continuous
  run_tac do
    liftM (b581Boundary "ACTUAL_TOTAL_ACTION_AND_MEASURE")
  let AP (r : S4) : C →ₗ[ℂ] C :=
    (IP (R r)).toLinearMap.comp ((P r).toLinearEquiv.toLinearMap.comp (XP r))
  let AM (r : S4) : C →ₗ[ℂ] C :=
    (IM (R r)).toLinearMap.comp ((M r).toLinearEquiv.toLinearMap.comp (XM r))
  let L (r : S4) : V →ₗ[ℂ] V := Xi.toLinearEquiv.toLinearMap.comp
    ((((AP r).prodMap (a • AM r)).withLpMap 2).comp Xi.symm.toLinearEquiv.toLinearMap)
  let S (r : S4) : V →L[ℂ] V := (L r).toContinuousLinearMap
  let T (p : S4) : V →L[ℂ] V := S (Rinv p)
  have hEval (r : S4) (y z : C) : S r (Xi (WithLp.toLp 2 (y,z))) =
      Xi (WithLp.toLp 2 (IP (R r) (P r (XP r y)), a • IM (R r) (M r (XM r z)))) := by
    change Xi (WithLp.toLp 2
      (((AP r).prodMap (a • AM r)) (WithLp.ofLp (Xi.symm (Xi (WithLp.toLp 2 (y,z))))))) = _
    rw [Xi.symm_apply_apply]
    rfl
  have hT (p : S4) (y z : C) : T (R p) (Xi (WithLp.toLp 2 (y,z))) =
      Xi (WithLp.toLp 2 (IP (R p) (P p (XP p y)), a • IM (R p) (M p (XM p z)))) := by
    change S (Rinv (R p)) (Xi (WithLp.toLp 2 (y,z))) = _
    rw [hLeft p, hEval]
  have hColP (y : C) : Continuous (fun r : S4 => IP (R r) (P r (XP r y))) :=
    hIPCont.comp (hTotalP.comp (hXPCont.comp (continuous_id.prodMk continuous_const)))
  have hColM (z : C) : Continuous (fun r : S4 => IM (R r) (M r (XM r z))) :=
    hIMCont.comp (hTotalM.comp (hXMCont.comp (continuous_id.prodMk continuous_const)))
  have hEvalCont (v : V) : Continuous (fun r : S4 => S r v) := by
    let w := Xi.symm v
    have hw : Xi (WithLp.toLp 2 ((WithLp.ofLp w).1, (WithLp.ofLp w).2)) = v := by
      rw [Prod.eta, WithLp.toLp_ofLp]
      exact Xi.apply_symm_apply v
    rw [← hw]
    simp_rw [hEval]
    have hScaled : Continuous (fun r : S4 =>
        a • IM (R r) (M r (XM r (WithLp.ofLp w).2))) := by
      have hMul : Continuous (fun z : ℂ × C => z.1 • z.2) := continuous_smul
      exact hMul.comp ((continuous_const : Continuous (fun _ : S4 => a)).prodMk
        (hColM (WithLp.ofLp w).2))
    exact Xi.continuous.comp ((WithLp.prod_continuous_toLp 2 C C).comp
      ((hColP (WithLp.ofLp w).1).prodMk hScaled))
  have hS : Continuous S :=
    continuous_of_basis_readouts (EuclideanSpace.basisFun (Fin (n+n)) ℂ).toBasis S
      (fun i => hEvalCont _)
  have hTCont : Continuous T := hS.comp hRinv
  run_tac do
    liftM (b581Boundary "ACTUAL_COORDINATE_FIELD_AND_CONTINUITY")
  refine ⟨T, hR, hRinv, hLeft, hMeasure, hTCont, hT, ?_⟩
  intro x
  obtain ⟨s, hs⟩ := Quotient.exists_rep (WithLp.ofLp x).1
  obtain ⟨t, ht⟩ := Quotient.exists_rep (WithLp.ofLp x).2
  change qP s = (WithLp.ofLp x).1 at hs
  change qM t = (WithLp.ofLp x).2 at ht
  have hx : x = (WithLp.toLp 2 (qP s, qM t) : H) := by
    apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_toLp, hs, ht, Prod.eta]
  obtain ⟨sR, hsR, hsVal⟩ := hUP s
  obtain ⟨tR, htR, htVal⟩ := hUM t
  obtain ⟨tA, htA, htaVal⟩ := hSmul a tR
  have hBx : B x = (WithLp.toLp 2 (qP sR, qM tA) : H) := by
    apply WithLp.ofLp_injective 2
    rw [hB, ← hs, ← ht, hsR, htR]
    exact Prod.ext rfl htA.symm
  have hIn : (fun p : S4 => J x (Rinv p)) =ᵐ[μ]
      fun p => Xi (WithLp.toLp 2 (IP (Rinv p) (s.1 (Rinv p)), IM (Rinv p) (t.1 (Rinv p)))) := by
    rw [hx]
    exact hMeasureInv.quasiMeasurePreserving.ae_eq_comp (hJ s t)
  have hOut : (fun p : S4 => J (B x) p) =ᵐ[μ]
      fun p => Xi (WithLp.toLp 2 (IP p (sR.1 p), IM p (tA.1 p))) := by
    rw [hBx]
    exact hJ sR tA
  have hAt (r p : S4) (hr : R r = p) :
      Xi (WithLp.toLp 2 (IP p (sR.1 p), IM p (a • tR.1 p))) =
        S r (Xi (WithLp.toLp 2 (IP r (s.1 r), IM r (t.1 r)))) := by
    subst p
    rw [hEval, hXP, hXM, hsVal, htVal, map_smul]
  filter_upwards [hOut, hIn, htaVal] with p ho hi ha
  rw [ho, hi, ha]
  exact hAt (Rinv p) p (hRight p)

run_cmd b581Boundary "DECLARATION_1"

run_cmd b581Boundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameChiralDeckCoordinateHeatAction
