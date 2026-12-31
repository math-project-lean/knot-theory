import KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
import KnotHolonomy.ProofExecution20261113.S4SmoothCoordinateL2Density
import KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure

noncomputable section

open scoped _root_.Topology _root_.KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeSmoothRoundL2Core

open Set Bundle Manifold Module KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.S4StereographicMetric KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory Function MeasureTheory Filter KnotHolonomy.ProofExecution20261113.S4RoundL2Projection KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace MeasureTheory ENNReal


universe u

private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev roundMeasure := S4RoundVolume.roundVolume
private abbrev AmbientL2 (n : ℕ) := Lp (Coordinates n) 2 roundMeasure

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B236:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_ac148c132c9a_B236_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B236" then
    IO.FS.withFile "B236_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem dense_smooth_raw_image
    {V : S4 → Type u}
    [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    [ChartedSpace (ModelProd E4 TensorModel) (Bundle.TotalSpace TensorModel V)]
    (n : ℕ) (I : (p : S4) → V p →ₗᵢ[ℂ] Coordinates n)
    (J : (p : S4) → Coordinates n →ₗ[ℂ] V p)
    (P : S4 → Coordinates n →L[ℂ] Coordinates n) (hP : Continuous P)
    (hBound : ∀ (p : S4) (y : Coordinates n), ‖P p y‖ ≤ ‖y‖)
    (hValue : ∀ (p : S4) (y : Coordinates n), P p y = I p (J p y))
    (hI : ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, Coordinates n) ∞
      (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd))
    (hJ : ContMDiff ((𝓡 4).prod 𝓘(ℝ, Coordinates n))
      ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × Coordinates n =>
        Bundle.TotalSpace.mk' TensorModel (E := V) y.1 (J y.1 y.2))) :
    let Q := roundL2FieldOperator n P hP hBound;
    let R := LinearMap.range Q.toLinearMap;
    ∀ (e : Quotient (roundL2SectionSetoid V) ≃ R)
      (hForward : ∀ s : RoundL2Raw V,
        (fun p : S4 => (e (Quotient.mk (roundL2SectionSetoid V) s)).1 p) =ᵐ[roundMeasure]
          (fun p : S4 => I p (s.1 p))),
    Dense {x : R | ∃ s : RoundL2Raw V,
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := V) p (s.1 p)) ∧
      e (Quotient.mk (roundL2SectionSetoid V) s) = x} := by
  intro Q R e hForward
  letI : IsFiniteMeasure roundMeasure :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  let T : C(S4, Coordinates n) →L[ℂ] AmbientL2 n :=
    ContinuousMap.toLp 2 roundMeasure ℂ
  have hAmbient : Dense {z : AmbientL2 n | ∃ f : C(S4, Coordinates n),
      ContMDiff (𝓡 4) 𝓘(ℝ, Coordinates n) ∞ (f : S4 → Coordinates n) ∧ T f = z} :=
    (S4SmoothCoordinateL2Density.smooth_coordinate_dense_actual_roundL2 n).2
  let Qrange (z : AmbientL2 n) : R := ⟨Q z, ⟨z, rfl⟩⟩
  have hContinuous : Continuous Qrange := Q.continuous.subtype_mk (fun z => ⟨z, rfl⟩)
  have hSurjective : Surjective Qrange := by
    intro x
    obtain ⟨z, hz⟩ := x.2
    exact ⟨z, Subtype.ext hz⟩
  refine (hSurjective.denseRange.dense_image hContinuous hAmbient).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨f, hf, rfl⟩ := hz
  let s (p : S4) : V p := J p (f p)
  let total (p : S4) : Bundle.TotalSpace TensorModel V :=
    Bundle.TotalSpace.mk' TensorModel p (s p)
  have hPair : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, Coordinates n)) ∞
      (fun p : S4 => (p, f p)) :=
    (contMDiff_id : ContMDiff (𝓡 4) (𝓡 4) ∞ (id : S4 → S4)).prodMk hf
  have hSmooth : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞ total :=
    hJ.comp hPair
  letI : MeasurableSpace (Bundle.TotalSpace TensorModel V) := borel _
  letI : BorelSpace (Bundle.TotalSpace TensorModel V) := ⟨rfl⟩
  have hMeas : AEMeasurable total roundMeasure :=
    hSmooth.continuous.measurable.aemeasurable
  have hCoordinates : Continuous (fun p : S4 => I p (s p)) :=
    hI.continuous.comp hSmooth.continuous
  have hNorm : Continuous (fun p : S4 => ‖s p‖) := by
    simpa only [LinearIsometry.norm_map] using hCoordinates.norm
  have hSquare : Continuous (fun p : S4 => ‖s p‖ ^ 2) :=
    (continuous_pow 2 : Continuous (fun x : ℝ => x ^ (2 : ℕ))).comp hNorm
  have hInt : Integrable (fun p : S4 => ‖s p‖ ^ 2) roundMeasure :=
    hSquare.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let raw : RoundL2Raw V := ⟨s, hMeas, hInt⟩
  refine ⟨raw, hSmooth, ?_⟩
  apply Subtype.ext
  apply Lp.ext
  change (fun p : S4 => (e (Quotient.mk (roundL2SectionSetoid V) raw)).1 p) =ᵐ[roundMeasure]
    (fun p : S4 => Q (T f) p)
  have hToLp : (fun p : S4 => T f p) =ᵐ[roundMeasure] (fun p : S4 => f p) :=
    ContinuousMap.coeFn_toLp (p := 2) roundMeasure (𝕜 := ℂ) f
  filter_upwards [hForward raw, roundL2FieldOperator_value n P hP hBound (T f), hToLp]
    with p he hq ht
  change (e (Quotient.mk (roundL2SectionSetoid V) raw)).1 p = Q (T f) p
  change Q (T f) p = P p (T f p) at hq
  calc
    (e (Quotient.mk (roundL2SectionSetoid V) raw)).1 p = I p (J p (f p)) := he
    _ = P p (f p) := (hValue p (f p)).symm
    _ = P p (T f p) := congrArg (P p) ht.symm
    _ = Q (T f) p := hq.symm

run_cmd recordBoundary "SMOOTH_RAW_RECONSTRUCTION_AND_PROJECTED_DENSITY_END"

theorem exists_native_smooth_roundL2_core :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∃ n : ℕ,
      let model := EuclideanSpace ℂ (Fin n);
      ∃ (Iplus : (p : S4) → TwistedPlus E p →ₗᵢ[ℂ] model)
        (Jplus : (p : S4) → model →ₗ[ℂ] TwistedPlus E p)
        (Iminus : (p : S4) → TwistedMinus E p →ₗᵢ[ℂ] model)
        (Jminus : (p : S4) → model →ₗ[ℂ] TwistedMinus E p)
        (Pplus Pminus : S4 → model →L[ℂ] model)
        (cPlus : Continuous Pplus)
        (bPlus : ∀ (p : S4) (y : model), ‖Pplus p y‖ ≤ ‖y‖)
        (cMinus : Continuous Pminus)
        (bMinus : ∀ (p : S4) (y : model), ‖Pminus p y‖ ≤ ‖y‖),
        let Qplus := roundL2FieldOperator n Pplus cPlus bPlus;
        let Qminus := roundL2FieldOperator n Pminus cMinus bMinus;
        let Rplus := LinearMap.range Qplus.toLinearMap;
        let Rminus := LinearMap.range Qminus.toLinearMap;
        ∃ (eplus : Quotient (roundL2SectionSetoid (TwistedPlus E)) ≃ Rplus)
          (eminus : Quotient (roundL2SectionSetoid (TwistedMinus E)) ≃ Rminus),
        IsClosed (Rplus : Set (Lp model 2 S4RoundVolume.roundVolume)) ∧
        (∀ (p : S4) (z : TwistedPlus E p), Jplus p (Iplus p z) = z) ∧
        (∀ (p : S4) (y : model), Pplus p y = Iplus p (Jplus p y)) ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
          (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) => Iplus q.proj q.snd) ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel y.1 (Jplus y.1 y.2)) ∧
        (∀ s : RoundL2Raw (TwistedPlus E),
          (fun p : S4 => (eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s)).1 p) =ᵐ[S4RoundVolume.roundVolume]
            (fun p : S4 => Iplus p (s.1 p))) ∧
        (∀ f : Rplus, ∃ s : RoundL2Raw (TwistedPlus E),
          eplus.symm f = Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s ∧
          ∀ p : S4, s.1 p = Jplus p (f.1 p)) ∧
        (∀ (s t : RoundL2Raw (TwistedPlus E)),
          inner ℂ (eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s)).1
            (eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) t)).1 =
              ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂S4RoundVolume.roundVolume) ∧
        (∀ s : RoundL2Raw (TwistedPlus E),
          ‖(eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s)).1‖ ^ 2 =
            ∫ p : S4, ‖s.1 p‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
        IsClosed (Rminus : Set (Lp model 2 S4RoundVolume.roundVolume)) ∧
        (∀ (p : S4) (z : TwistedMinus E p), Jminus p (Iminus p z) = z) ∧
        (∀ (p : S4) (y : model), Pminus p y = Iminus p (Jminus p y)) ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
          (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) => Iminus q.proj q.snd) ∧
        ContMDiff ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
          (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel y.1 (Jminus y.1 y.2)) ∧
        (∀ s : RoundL2Raw (TwistedMinus E),
          (fun p : S4 => (eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s)).1 p) =ᵐ[S4RoundVolume.roundVolume]
            (fun p : S4 => Iminus p (s.1 p))) ∧
        (∀ f : Rminus, ∃ s : RoundL2Raw (TwistedMinus E),
          eminus.symm f = Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s ∧
          ∀ p : S4, s.1 p = Jminus p (f.1 p)) ∧
        (∀ (s t : RoundL2Raw (TwistedMinus E)),
          inner ℂ (eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s)).1
            (eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) t)).1 =
              ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂S4RoundVolume.roundVolume) ∧
        (∀ s : RoundL2Raw (TwistedMinus E),
          ‖(eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s)).1‖ ^ 2 =
            ∫ p : S4, ‖s.1 p‖ ^ 2 ∂S4RoundVolume.roundVolume) ∧
        Dense {x : Rplus | ∃ s : RoundL2Raw (TwistedPlus E),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) p (s.1 p)) ∧
          eplus (Quotient.mk (roundL2SectionSetoid (TwistedPlus E)) s) = x} ∧
        Dense {x : Rminus | ∃ s : RoundL2Raw (TwistedMinus E),
          ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
            (fun p : S4 => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) p (s.1 p)) ∧
          eminus (Quotient.mk (roundL2SectionSetoid (TwistedMinus E)) s) = x} := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  obtain ⟨n, Iplus, Jplus, Iminus, Jminus, Pplus, Pminus, cPlus, bPlus, cMinus, bMinus,
    eplus, eminus, hCp, hLeftPlus, hValuePlus, hIplus, hJplus, hFp, hIp, hInnp, hNp,
    hCm, hLeftMinus, hValueMinus, hIminus, hJminus, hFm, hIm, hInnm, hNm⟩ :=
    S4NativeRoundL2Quotient.exists_native_roundL2_quotient E
  have hPlus := dense_smooth_raw_image (V := TwistedPlus E)
    n Iplus Jplus Pplus cPlus bPlus hValuePlus hIplus hJplus eplus hFp
  have hMinus := dense_smooth_raw_image (V := TwistedMinus E)
    n Iminus Jminus Pminus cMinus bMinus hValueMinus hIminus hJminus eminus hFm
  exact ⟨n, Iplus, Jplus, Iminus, Jminus, Pplus, Pminus, cPlus, bPlus, cMinus, bMinus,
    eplus, eminus, hCp, hLeftPlus, hValuePlus, hIplus, hJplus, hFp, hIp, hInnp, hNp,
    hCm, hLeftMinus, hValueMinus, hIminus, hJminus, hFm, hIm, hInnm, hNm, hPlus, hMinus⟩

run_cmd recordBoundary "NATIVE_CHIRAL_CORES_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeSmoothRoundL2Core
