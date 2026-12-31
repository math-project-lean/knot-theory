import KnotHolonomy.ProofExecution20261113.S4SameOriginalRawDiracRotationCovariance
import KnotHolonomy.ProofExecution20261113.S4OriginalRotationPreservesRoundMeasure
import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory Function Bundle Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators _root_.Topology Manifold ContDiff TensorProduct InnerProductSpace Matrix Matrix.Norms.Elementwise ComplexConjugate

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedClifford.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SameOriginalSmoothDiracCoreInvariant

universe u

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  let message := s!"B579:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_df0acd498ad1_B579_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B579" then
    IO.FS.withFile "B579_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  Lean.logInfo m!"{message}"

run_cmd recordBoundary "BEGIN"

private abbrev Sphere := S4StereographicMetric.S4
private abbrev rotate := RoundS4CyclicGeometry.sphereRotate

private theorem rotate_cancel (θ : ℝ) (p : Sphere) :
    rotate θ (rotate (-θ) p) = p := by
  change RoundS4CyclicGeometry.sphereRotate θ (RoundS4CyclicGeometry.sphereRotate (-θ) p) = p
  rw [RoundS4CyclicGeometry.sphereRotate_add, add_neg_cancel, RoundS4CyclicGeometry.sphereRotate_zero]

private theorem round_inverse_preserving (θ : ℝ) :
    letI : MeasurableSpace Sphere := S4RoundVolume.borelMeasurableSpace
    MeasurePreserving (rotate (-θ)) S4RoundVolume.roundVolume S4RoundVolume.roundVolume := by
  obtain ⟨_, _, _, _, _, h⟩ :=
    S4OriginalRotationPreservesRoundMeasure.original_sphere_rotation_preserves_exact_round_volume (-θ)
  exact h

run_cmd recordBoundary "ACTUAL_ROUND_INVERSE"

private theorem transformed_core_edge {B : Type} [MeasurableSpace B]
    {V W : B → Type u} {RV RW SV SW : Type u}
    (R Q : B → B) (hInv : Function.RightInverse Q R)
    (μ : Measure B) (hQ : MeasurePreserving Q μ μ)
    (sv : RV → (p : B) → V p) (tw : RW → (p : B) → W p)
    (qV : RV → SV) (qW : RW → SW)
    (UV : SV → SV) (UW : SW → SW)
    (smooth : ((p : B) → V p) → Prop)
    (D : ((p : B) → V p) → (p : B) → W p)
    (LV : (p : B) → V p → V (R p)) (LW : (p : B) → W p → W (R p))
    (hD : ∀ s, smooth s → ∃ r, smooth r ∧
      (∀ p, r (R p) = LV p (s p)) ∧ (∀ p, D r (R p) = LW p (D s p)))
    (hV : ∀ s, ∃ t, UV (qV s) = qV t ∧ ∀ p, sv t (R p) = LV p (sv s p))
    (hW : ∀ s, ∃ t, UW (qW s) = qW t ∧ ∀ p, tw t (R p) = LW p (tw s p)) :
    let core : Set (SV × SW) := {x | ∃ (s : RV) (t : RW),
      smooth (sv s) ∧ (∀ᵐ p ∂μ, tw t p = D (sv s) p) ∧ x = (qV s, qW t)}
    ∀ x y, (x, y) ∈ core → (UV x, UW y) ∈ core := by
  intro core x y hxy
  obtain ⟨s, t, hs, ht, hxy⟩ := hxy
  obtain ⟨sR, hsQ, hsValue⟩ := hV s
  obtain ⟨tR, htQ, htValue⟩ := hW t
  obtain ⟨σR, hσR, hσValue, hCov⟩ := hD (sv s) hs
  have hSection : sv sR = σR := by
    funext q
    obtain ⟨p, rfl⟩ := hInv.surjective q
    exact (hsValue p).trans (hσValue p).symm
  have hTransformed : ∀ᵐ q ∂μ, tw tR q = D σR q := by
    have hTransported : ∀ᵐ q ∂μ, tw t (Q q) = D (sv s) (Q q) :=
      hQ.quasiMeasurePreserving.ae ht
    filter_upwards [hTransported] with q hq
    have hAt : tw tR (R (Q q)) = D σR (R (Q q)) := calc
      _ = LW (Q q) (tw t (Q q)) := htValue (Q q)
      _ = LW (Q q) (D (sv s) (Q q)) := congrArg (LW (Q q)) hq
      _ = _ := (hCov (Q q)).symm
    exact (congrArg (fun q => tw tR q = D σR q) (hInv q)).mp hAt
  have hCoordinates := Prod.mk.inj hxy
  refine ⟨sR, tR, ?_, ?_, ?_⟩
  · rw [hSection]
    exact hσR
  · simpa only [hSection] using hTransformed
  · exact Prod.ext ((congrArg UV hCoordinates.1).trans hsQ)
      ((congrArg UW hCoordinates.2).trans htQ)

run_cmd recordBoundary "GENERIC_ACTUAL_CORE_EDGE"

run_cmd recordBoundary "EXACT_BOTH_CHIRAL_CORES_BEGIN"

theorem same_native_quotient_action_preserves_both_original_smooth_dirac_cores :
  letI : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ);
  let S4 := S4StereographicMetric.S4;
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
    (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber) (θ : ℝ),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    let R := RoundS4CyclicGeometry.sphereRotate θ;
    let F := ASDSectors.SU2Model;
    let dR := fun p : S4 => mfderiv (𝓡 4) (𝓡 4) R p;
    let SmoothFund := fun t : (p : S4) → E.Fiber p =>
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' F p (t p));
    let SmoothPlus := fun s : (p : S4) → TwistedPlus E p =>
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p));
    let SmoothMinus := fun s : (p : S4) → TwistedMinus E p =>
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p));
    ∀ (d : (p : S4) → E.Fiber p ≃ₗᵢ[ℂ] E.Fiber (R p))
      (P : (p : S4) → TwistedPlus E p ≃ₗᵢ[ℂ] TwistedPlus E (R p))
      (M : (p : S4) → TwistedMinus E p ≃ₗᵢ[ℂ] TwistedMinus E (R p)),
      (∀ (f : S4 → ℂ) (t : (p : S4) → E.Fiber p),
        ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f → SmoothFund t →
        ∀ (p : S4) (v : TangentSpace (𝓡 4) p),
          A (fun x => f x • t x) p v =
            f p • A t p v + (mvfderiv (𝓡 4) f p v) • t p) →
      ContMDiff ((𝓡 4).prod 𝓘(ℝ,F)) ((𝓡 4).prod 𝓘(ℝ,F)) ∞
        (fun z : Bundle.TotalSpace F E.Fiber =>
          Bundle.TotalSpace.mk' F (R z.proj) (d z.proj z.snd)) →
      (∀ (t : (p : S4) → E.Fiber p), SmoothFund t →
        ∃ tR : (p : S4) → E.Fiber p,
          SmoothFund tR ∧ (∀ p : S4, tR (R p) = d p (t p)) ∧
          (∀ (p : S4) (v : TangentSpace (𝓡 4) p),
            A tR (R p) (dR p v) = d p (A t p v))) →
      (∀ (p : S4) (z : NativePlus p) (x : E.Fiber p),
        P p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftPlus θ p z ⊗ₜ[ℂ] d p x) →
      (∀ (p : S4) (z : NativeMinus p) (x : E.Fiber p),
        M p (z ⊗ₜ[ℂ] x) = S4NativeSpinLift.liftMinus θ p z ⊗ₜ[ℂ] d p x) →
      letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
      let μ := S4RoundVolume.roundVolume;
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
        ∀ (iSP : InnerProductSpace ℂ SP) (iSM : InnerProductSpace ℂ SM),
          letI : InnerProductSpace ℂ SP := iSP;
          letI : InnerProductSpace ℂ SM := iSM;
          ∀ (UP : SP ≃ₗᵢ[ℂ] SP) (UM : SM ≃ₗᵢ[ℂ] SM),
            (∀ s : RP, ∃ t : RP, UP (qP s) = qP t ∧ ∀ p : S4, t.1 (R p) = P p (s.1 p)) →
            (∀ s : RM, ∃ t : RM, UM (qM s) = qM t ∧ ∀ p : S4, t.1 (R p) = M p (s.1 p)) →
            let coreP : Set (SP × SM) := {x | ∃ (s : RP) (t : RM),
              SmoothPlus s.1 ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracPlus E A s.1 p) ∧ x = (qP s, qM t)};
            let coreM : Set (SM × SP) := {x | ∃ (s : RM) (t : RP),
              SmoothMinus s.1 ∧ (∀ᵐ p ∂μ, t.1 p = S4TwistedDirac.diracMinus E A s.1 p) ∧ x = (qM s, qP t)};
            (∀ (x : SP) (y : SM), (x,y) ∈ coreP → (UP x, UM y) ∈ coreP) ∧
            (∀ (x : SM) (y : SP), (x,y) ∈ coreM → (UM x, UP y) ∈ coreM) := by
  let _ : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
    PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
  dsimp only
  intro E A θ
  let _ := (plusRealPrebundle E).totalSpaceTopology
  let _ := (minusRealPrebundle E).totalSpaceTopology
  let _ := (plusRealPrebundle E).toFiberBundle
  let _ := (minusRealPrebundle E).toFiberBundle
  let _ := (plusRealPrebundle E).toVectorBundle
  let _ := (minusRealPrebundle E).toVectorBundle
  let _ := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  let _ := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  let _ : MeasurableSpace Sphere := S4RoundVolume.borelMeasurableSpace
  let R := rotate θ
  let Q := rotate (-θ)
  let μ := S4RoundVolume.roundVolume
  let VP := TwistedPlus E
  let VM := TwistedMinus E
  let RP := S4NativeRoundL2Quotient.RoundL2Raw VP
  let RM := S4NativeRoundL2Quotient.RoundL2Raw VM
  let SP := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VP)
  let SM := Quotient (S4NativeRoundL2Quotient.roundL2SectionSetoid VM)
  let qP : RP → SP := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VP)
  let qM : RM → SM := Quotient.mk (S4NativeRoundL2Quotient.roundL2SectionSetoid VM)
  let smoothP (s : (p : Sphere) → VP p) :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : Sphere => Bundle.TotalSpace.mk' TensorModel p (s p))
  let smoothM (s : (p : Sphere) → VM p) :=
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p : Sphere => Bundle.TotalSpace.mk' TensorModel p (s p))
  intro d P M hLeib hd hFund hP hM gSP gSM
  let _ : NormedAddCommGroup SP := gSP
  let _ : NormedAddCommGroup SM := gSM
  intro iSP iSM
  let _ : InnerProductSpace ℂ SP := iSP
  let _ : InnerProductSpace ℂ SM := iSM
  intro UP UM hUP hUM
  have hInv : Function.RightInverse Q R := rotate_cancel θ
  have hQ : MeasurePreserving Q μ μ := round_inverse_preserving θ
  have hRawP :=
    S4SameOriginalRawDiracRotationCovariance.original_raw_dirac_plus_covariant_under_same_twisted_rotation
      E A θ d P M hLeib hd hFund hP hM
  have hRawM :=
    S4SameOriginalRawDiracRotationCovariance.original_raw_dirac_minus_covariant_under_same_twisted_rotation
      E A θ d P M hLeib hd hFund hP hM
  exact ⟨
    transformed_core_edge R Q hInv μ hQ
      (fun s : RP => s.1) (fun t : RM => t.1) qP qM UP UM smoothP
      (S4TwistedDirac.diracPlus E A) (fun p z => P p z) (fun p z => M p z) hRawP hUP hUM,
    transformed_core_edge R Q hInv μ hQ
      (fun s : RM => s.1) (fun t : RP => t.1) qM qP UM UP smoothM
      (S4TwistedDirac.diracMinus E A) (fun p z => M p z) (fun p z => P p z) hRawM hUM hUP⟩

run_cmd recordBoundary "EXACT_BOTH_CHIRAL_CORES_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameOriginalSmoothDiracCoreInvariant
