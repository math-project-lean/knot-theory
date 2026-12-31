import KnotHolonomy.ProofExecution20261113.S4TwistedFiniteCoordinateProjector
import KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open scoped Topology
open Set Bundle Manifold Module Function Filter MeasureTheory
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open S4RoundL2Projection
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace MeasureTheory ENNReal
open scoped KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B234:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_492ae900d6d1_B234_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B234" then
    IO.FS.withFile "B234_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

abbrev RoundL2Raw :
  ∀ (V : S4 → Type u) [∀ p, Norm (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)], Type u := by
  intro V _ _
  letI : MeasurableSpace (Bundle.TotalSpace TensorModel V) := borel _
  exact {s : (p : S4) → V p // AEMeasurable
    (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p)) S4RoundVolume.roundVolume ∧
    Integrable (fun p : S4 => ‖s p‖ ^ 2) S4RoundVolume.roundVolume}

theorem roundL2Raw_value :
  ∀ (V : S4 → Type u) [∀ p, Norm (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)],
    letI : MeasurableSpace (Bundle.TotalSpace TensorModel V) := borel _;
    RoundL2Raw V =
      {s : (p : S4) → V p // AEMeasurable
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s p)) S4RoundVolume.roundVolume ∧
        Integrable (fun p : S4 => ‖s p‖ ^ 2) S4RoundVolume.roundVolume} := by
  intro V _ _
  rfl

def roundL2SectionSetoid :
  ∀ (V : S4 → Type u) [∀ p, Norm (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)],
    Setoid (RoundL2Raw V) := by
  intro V _ _
  refine ⟨fun s t => ∀ᵐ p ∂S4RoundVolume.roundVolume, s.1 p = t.1 p, ⟨?_, ?_, ?_⟩⟩
  · intro s
    exact Filter.Eventually.of_forall (fun _ => rfl)
  · intro s t h
    filter_upwards [h] with p hp using hp.symm
  · intro s t r hst htr
    filter_upwards [hst, htr] with p hp hq using hp.trans hq

theorem roundL2SectionSetoid_value :
  ∀ (V : S4 → Type u) [∀ p, Norm (V p)]
    [TopologicalSpace (Bundle.TotalSpace TensorModel V)],
    ∀ (s t : RoundL2Raw V),
      (roundL2SectionSetoid V).r s t ↔
        ∀ᵐ p ∂S4RoundVolume.roundVolume, s.1 p = t.1 p := by
  intro V _ _ s t
  rfl

run_cmd recordBoundary "LITERAL_RAW_AND_AE_SETOID_END"


private abbrev Coordinates (n : ℕ) := EuclideanSpace ℂ (Fin n)
private abbrev RoundL2 (n : ℕ) := Lp (Coordinates n) 2 S4RoundVolume.roundVolume
private abbrev μ := S4RoundVolume.roundVolume

section ChiralQuotient

variable {V : S4 → Type u}
variable [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
variable [TopologicalSpace (Bundle.TotalSpace TensorModel V)]

private theorem coordinate_memLp (n : ℕ)
    (I : (p : S4) → V p →ₗᵢ[ℂ] Coordinates n)
    (hI : Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd))
    (s : RoundL2Raw V) :
    MemLp (fun p : S4 => I p (s.1 p)) 2 μ := by
  letI : MeasurableSpace (Bundle.TotalSpace TensorModel V) := borel _
  letI : BorelSpace (Bundle.TotalSpace TensorModel V) := ⟨rfl⟩
  have hBundle : AEMeasurable
      (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (s.1 p)) μ := s.2.1
  have hMeas : AEMeasurable (fun p : S4 => I p (s.1 p)) μ :=
    hI.measurable.comp_aemeasurable' hBundle
  apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).2
  simpa only [LinearIsometry.norm_map] using s.2.2

private def reconstruct_raw (n : ℕ)
    (I : (p : S4) → V p →ₗᵢ[ℂ] Coordinates n)
    (J : (p : S4) → Coordinates n →ₗ[ℂ] V p)
    (hJ : Continuous (fun y : S4 × Coordinates n =>
      Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2)))
    (f : RoundL2 n)
    (hFixed : ∀ᵐ p ∂μ, I p (J p (f p)) = f p) :
    RoundL2Raw V := by
  let s (p : S4) : V p := J p (f p)
  refine ⟨s, ?_, ?_⟩
  · letI : MeasurableSpace (Bundle.TotalSpace TensorModel V) := borel _
    letI : BorelSpace (Bundle.TotalSpace TensorModel V) := ⟨rfl⟩
    have hf : Measurable (fun p : S4 => f p) := (Lp.stronglyMeasurable f).measurable
    have hpair : Measurable (fun p : S4 => (p, f p)) := measurable_id.prodMk hf
    exact hJ.measurable.comp_aemeasurable' hpair.aemeasurable
  · have hSq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
    apply (integrable_congr ?_).mp hSq
    filter_upwards [hFixed] with p hp
    change ‖f p‖ ^ 2 = ‖J p (f p)‖ ^ 2
    calc
      ‖f p‖ ^ 2 = ‖I p (J p (f p))‖ ^ 2 :=
        congrArg (fun y : Coordinates n => ‖y‖ ^ 2) hp.symm
      _ = ‖J p (f p)‖ ^ 2 := by rw [(I p).norm_map]

run_cmd recordBoundary "NATIVE_MEASURABLE_ANALYSIS_AND_SYNTHESIS_END"

private theorem identify_quotient (n : ℕ)
    (I : (p : S4) → V p →ₗᵢ[ℂ] Coordinates n)
    (J : (p : S4) → Coordinates n →ₗ[ℂ] V p)
    (P : S4 → Coordinates n →L[ℂ] Coordinates n) (hP : Continuous P)
    (hNorm : ∀ (p : S4) (y : Coordinates n), ‖P p y‖ ≤ ‖y‖)
    (hLeft : ∀ (p : S4) (z : V p), J p (I p z) = z)
    (hValue : ∀ (p : S4) (y : Coordinates n), P p y = I p (J p y))
    (hIdem : ∀ (p : S4) (y : Coordinates n), P p (P p y) = P p y)
    (hI : Continuous (fun q : Bundle.TotalSpace TensorModel V => I q.proj q.snd))
    (hJ : Continuous (fun y : S4 × Coordinates n =>
      Bundle.TotalSpace.mk' TensorModel y.1 (J y.1 y.2))) :
    let Q := roundL2FieldOperator n P hP hNorm
    let R := LinearMap.range Q.toLinearMap
    ∃ e : Quotient (roundL2SectionSetoid V) ≃ R,
      IsClosed (R : Set (RoundL2 n)) ∧
      (∀ s : RoundL2Raw V,
        (fun p : S4 => (e (Quotient.mk (roundL2SectionSetoid V) s)).1 p) =ᵐ[μ]
          (fun p : S4 => I p (s.1 p))) ∧
      (∀ f : R, ∃ s : RoundL2Raw V,
        e.symm f = Quotient.mk (roundL2SectionSetoid V) s ∧
        ∀ p : S4, s.1 p = J p (f.1 p)) ∧
      (∀ (s t : RoundL2Raw V),
        inner ℂ (e (Quotient.mk (roundL2SectionSetoid V) s)).1
          (e (Quotient.mk (roundL2SectionSetoid V) t)).1 =
          ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ) ∧
      (∀ s : RoundL2Raw V,
        ‖(e (Quotient.mk (roundL2SectionSetoid V) s)).1‖ ^ 2 =
          ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ) := by
  intro Q R
  have hField := roundL2FieldOperator_projection n P hP hNorm hIdem
  have hClosed : IsClosed (R : Set (RoundL2 n)) := hField.2.2.1
  have hRange (f : RoundL2 n) : f ∈ R ↔ (fun p : S4 => P p (f p)) =ᵐ[μ] f :=
    hField.2.2.2 f

  let encode (s : RoundL2Raw V) : RoundL2 n :=
    (coordinate_memLp n I hI s).toLp (fun p : S4 => I p (s.1 p))
  have hEncode (s : RoundL2Raw V) : (fun p : S4 => encode s p) =ᵐ[μ]
      (fun p : S4 => I p (s.1 p)) :=
    (coordinate_memLp n I hI s).coeFn_toLp
  have hEncodeRange (s : RoundL2Raw V) : encode s ∈ R := by
    apply (hRange (encode s)).2
    filter_upwards [hEncode s] with p hp
    change encode s p = I p (s.1 p) at hp
    change P p (encode s p) = encode s p
    rw [hp, hValue, hLeft]
  let pack (s : RoundL2Raw V) : R := ⟨encode s, hEncodeRange s⟩
  have hPack (s t : RoundL2Raw V) (h : (roundL2SectionSetoid V).r s t) : pack s = pack t := by
    apply Subtype.ext
    apply Lp.ext
    have hst : ∀ᵐ p ∂μ, s.1 p = t.1 p := h
    filter_upwards [hEncode s, hEncode t, hst] with p hs ht hp
    change encode s p = encode t p
    exact hs.trans ((congrArg (I p) hp).trans ht.symm)
  have hFixed (f : R) : ∀ᵐ p ∂μ, I p (J p (f.1 p)) = f.1 p := by
    filter_upwards [(hRange f.1).1 f.2] with p hp
    exact (hValue p (f.1 p)).symm.trans hp
  let chosen (f : R) : RoundL2Raw V := reconstruct_raw n I J hJ f.1 (hFixed f)
  let e : Quotient (roundL2SectionSetoid V) ≃ R :=
    { toFun := Quotient.lift pack hPack
      invFun := fun f => Quotient.mk (roundL2SectionSetoid V) (chosen f)
      left_inv := by
        intro q
        refine Quotient.inductionOn q ?_
        intro s
        apply Quotient.sound
        change ∀ᵐ p ∂μ, (chosen (pack s)).1 p = s.1 p
        filter_upwards [hEncode s] with p hp
        change J p (encode s p) = s.1 p
        change encode s p = I p (s.1 p) at hp
        rw [hp, hLeft]
      right_inv := by
        intro f
        apply Subtype.ext
        apply Lp.ext
        change (fun p : S4 => encode (chosen f) p) =ᵐ[μ] (fun p : S4 => f.1 p)
        filter_upwards [hEncode (chosen f), hFixed f] with p hs hp
        exact hs.trans hp }
  have hForward (s : RoundL2Raw V) :
      (fun p : S4 => (e (Quotient.mk (roundL2SectionSetoid V) s)).1 p) =ᵐ[μ]
        (fun p : S4 => I p (s.1 p)) :=
    hEncode s
  have hInner (s t : RoundL2Raw V) :
      inner ℂ (e (Quotient.mk (roundL2SectionSetoid V) s)).1
        (e (Quotient.mk (roundL2SectionSetoid V) t)).1 =
          ∫ p : S4, inner ℂ (s.1 p) (t.1 p) ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hForward s, hForward t] with p hs ht
    rw [hs, ht]
    exact (I p).inner_map_map (s.1 p) (t.1 p)
  refine ⟨e, hClosed, hForward, ?_, hInner, ?_⟩
  · intro f
    exact ⟨chosen f, rfl, fun _ => rfl⟩
  · intro s
    let f := (e (Quotient.mk (roundL2SectionSetoid V) s)).1
    have hpoint (p : S4) : inner ℂ (s.1 p) (s.1 p) = ((‖s.1 p‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_pow] using!
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (s.1 p))
    calc
      ‖f‖ ^ 2 = Complex.re (inner ℂ f f) := norm_sq_eq_re_inner (𝕜 := ℂ) f
      _ = Complex.re (∫ p : S4, inner ℂ (s.1 p) (s.1 p) ∂μ) := congrArg Complex.re (hInner s s)
      _ = ∫ p : S4, ‖s.1 p‖ ^ 2 ∂μ := by
        simp_rw [hpoint]
        rw [integral_complex_ofReal, Complex.ofReal_re]

end ChiralQuotient

run_cmd recordBoundary "QUOTIENT_RANGE_INNER_AND_NORM_END"

theorem exists_native_roundL2_quotient :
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
          ∫ p : S4, ‖s.1 p‖ ^ 2 ∂S4RoundVolume.roundVolume) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  obtain ⟨n, Iplus, Jplus, Iminus, Jminus, Pplus, Pminus,
    hLeftPlus, _hAdjPlus, hIplus, hJplus, cPlus, hValuePlus, bPlus, hIdemPlus,
    hLeftMinus, _hAdjMinus, hIminus, hJminus, cMinus, hValueMinus, bMinus, hIdemMinus⟩ :=
    S4TwistedFiniteCoordinateProjector.exists_twisted_finite_coordinate_projectors E
  obtain ⟨eplus, hCp, hFp, hIp, hInnp, hNp⟩ :=
    identify_quotient (V := TwistedPlus E) n Iplus Jplus Pplus cPlus bPlus hLeftPlus hValuePlus
      hIdemPlus hIplus.continuous (by exact hJplus.continuous)
  obtain ⟨eminus, hCm, hFm, hIm, hInnm, hNm⟩ :=
    identify_quotient (V := TwistedMinus E) n Iminus Jminus Pminus cMinus bMinus hLeftMinus
      hValueMinus hIdemMinus hIminus.continuous (by exact hJminus.continuous)
  exact ⟨n, Iplus, Jplus, Iminus, Jminus, Pplus, Pminus, cPlus, bPlus, cMinus, bMinus,
    eplus, eminus, hCp, hLeftPlus, hValuePlus, hIplus, hJplus, hFp, hIp, hInnp, hNp,
    hCm, hLeftMinus, hValueMinus, hIminus, hJminus, hFm, hIm, hInnm, hNm⟩

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeRoundL2Quotient
