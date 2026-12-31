import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeJetsHaveActualProductL2Bounds
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarCompletionHasItsActualStrongEndRestriction
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarTimeJetsAreTheirActualStrongCylinderLimits

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1123:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_528f9d186544_B1123_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open CovariantSobolev
open private smooth_add smooth_smul weightedJet_add weightedJet_smul from
  KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace
open private actual_boundary_input_off from
  KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeJetsHaveActualProductL2Bounds

private theorem deriv_diff_on_positive_time {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g h : ℝ → V} (heq : EqOn h (fun s => f s - g s) (Ioi 1))
    (hf : ∀ s ∈ Ioi (1 : ℝ), ContDiffAt ℝ ∞ f s)
    (hg : ∀ s ∈ Ioi (1 : ℝ), ContDiffAt ℝ ∞ g s) {t : ℝ} (ht : 1 < t) :
    deriv h t = deriv f t - deriv g t ∧
      deriv (deriv h) t = deriv (deriv f) t - deriv (deriv g) t := by
  have h₁ : EqOn (deriv h) (fun s => deriv f s - deriv g s) (Ioi 1) := by
    intro s hs
    exact (heq.eventuallyEq_of_mem (Ioi_mem_nhds hs)).deriv_eq.trans
      (deriv_sub ((hf s hs).differentiableAt (by simp))
        ((hg s hs).differentiableAt (by simp)))
  have hd {k : ℝ → V} (hk : ContDiffAt ℝ ∞ k t) : DifferentiableAt ℝ (deriv k) t := by
    have hf' : ContDiffAt ℝ 1 (fderiv ℝ k) t := hk.fderiv_right (by simp)
    have hc := hf'.clm_apply (contDiffAt_const (c := (1 : ℝ)))
    exact hc.differentiableAt (by decide)
  exact ⟨h₁ ht, (h₁.eventuallyEq_of_mem (Ioi_mem_nhds ht)).deriv_eq.trans
    (deriv_sub (hd (hf t ht)) (hd (hg t ht)))⟩

private theorem strong_limit_of_rank_contractions {V W : Type*}
    [NormedAddCommGroup V] [NormedAddCommGroup W] [CompleteSpace W]
    {b : ℕ → V} {x : V} {a : ℕ → W} (hb : Tendsto b atTop (𝓝 x))
    (hNorm : ∀ n, ‖a n‖ ≤ ‖b n‖)
    (hDiff : ∀ n m, ‖a n - a m‖ ≤ ‖b n - b m‖) :
    ∃ y, Tendsto a atTop (𝓝 y) ∧ ‖y‖ ≤ ‖x‖ := by
  have hc : CauchySeq a := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun p : ℕ × ℕ => ?_)
      (cauchySeq_iff_tendsto_dist_atTop_0.mp hb.cauchySeq)
    simpa only [dist_eq_norm] using hDiff p.1 p.2
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y,hy,le_of_tendsto_of_tendsto hy.norm hb.norm (Eventually.of_forall hNorm)⟩

run_cmd recordBoundary "CONTRACTION_AND_TIME_DIFFERENCE_HELPERS"

set_option linter.unusedTactic false in
theorem the_same_original_completed_scalar_jets_restrict_strongly_to_the_actual_cylinder :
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
  let timeSet : Set ℝ := Set.Ioi 1;
  let Time := ↥timeSet;
  let E := fun e : Bool =>
    KnotHolonomy.Family.KnotComplement.Complement (ASDGeometry.endKnot (K := K) e);
  let Cyl := fun e => E e × Time;
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let timeVol := (volume : Measure ℝ).comap (Subtype.val : Time → ℝ);
  let cylVol := fun e : Bool => (baseVol e).prod timeVol;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let g := S.metricData.metric;
  let E4 := S.bundle;
  let Tensor := ASDAdjoint.CovariantTensor E4 0;
  let Color := KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      ∃ cyl : ∀ e : Bool, Cyl e ≃ₜ (region e : Set P),
        (∀ e (p : Cyl e),
          (((cyl e p).val : P).val : Completion.Ambient disk) =
            endMap e (p.1.val,⟨p.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) p.2.property⟩)) ∧
        (∀ e (p : Cyl e), readTime e (cyl e p).val = p.2.val) ∧
        (∀ e, Measure.map (fun p : Cyl e => (cyl e p).val) (cylVol e) =
          S.measure.restrict (region e)) ∧
        let Sob := ASDDomains.Sobolev E4 S.adjoint S.atlas g S.measure
          S.reference.val.val S.nativeAdjoint 0 2;
        let Core := ASDDomains.OrbifoldCore E4 S.adjoint S.atlas g S.measure
          S.reference.val.val S.nativeAdjoint 0 2;
        let ofCore := fun a : Core => ASDDomains.ofCore E4 S.adjoint S.atlas g S.measure
          S.reference.val.val S.nativeAdjoint 0 2 a;
        let Phys := fun (x : Sob) (t : Tensor) => ASDDomains.PhysicalRealization
          E4 S.adjoint S.atlas g S.measure S.reference.val.val S.nativeAdjoint 0 2 S.weight x t;
        ∀ (e : Bool) (fallback : Completion.PositiveTime) (a : ℕ → Core) (x : Sob) (T : Tensor),
          Tendsto (fun n => ofCore (a n)) atTop (𝓝 x) → Phys x T →
          let coeff := fun (F : Tensor) (p : E e) (t : ℝ) => (idColor
            (originalModelAdjointCoefficientRetraction
              ((originalActualAdjointEndSection E4 e (fun q => F q 0)
                (p.val,if hs : 0 < t then (⟨t,hs⟩ : Completion.PositiveTime) else fallback)).restrictScalars ℝ)) : Color);
          let profile := fun (F : Tensor) (j : Fin 3) (z : Cyl e) =>
            if j.val = 0 then coeff F z.1 z.2.val
            else if j.val = 1 then deriv (coeff F z.1) z.2.val
            else deriv (deriv (coeff F z.1)) z.2.val;
          let normalize := fun q : P => (S.weight q)⁻¹ • T q;
          ∃ (v : Fin 3 → ℕ → Lp Color 2 (cylVol e)) (y : Fin 3 → Lp Color 2 (cylVol e)),
            (∀ (j : Fin 3) (n : ℕ),
              (fun z => v j n z) =ᵐ[cylVol e] profile (a n).val.val j) ∧
            (∀ (j : Fin 3) (n m : ℕ),
              ‖v j n - v j m‖ ≤ ‖(ofCore (a n)).val j - (ofCore (a m)).val j‖) ∧
            (∀ j : Fin 3, Tendsto (v j) atTop (𝓝 (y j)) ∧ ‖y j‖ ≤ ‖x.val j‖) ∧
            (fun z => y 0 z) =ᵐ[cylVol e]
              fun z => idColor (originalActualAdjointEndCoefficient E4 e (cyl e z).val
                (normalize (cyl e z).val 0))

    := by
  classical
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  let := S.adjoint.fiberBundle
  let := S.adjoint.vectorBundle
  let := S.adjoint.smoothBundle
  let : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  intro timeSet Time E Cyl baseVol timeVol cylVol endMap g E4 Tensor Color idColor
    hGeom hWeight region readTime hOpen hRegion hTime
  obtain ⟨cyl,hChart,hReadTime,hMap,hProfiles⟩ :=
    OriginalASDEndTimeJetsHaveActualProductL2Bounds.same_original_cfc_jets_control_the_literal_end_time_derivatives_in_L2
      S hGeom hWeight region readTime hOpen hRegion hTime
  refine ⟨cyl,hChart,hReadTime,hMap,?_⟩
  intro Sob Core ofCore Phys e fallback a x T hX hPhys coeff profile normalize
  run_tac liftM (recordBoundary "SAME_PRODUCT_CHART_AND_ACTUAL_CORE_SEQUENCE")

  let J (F : Tensor) (j : Fin 3) :=
    weightedJet ASDAdjoint.AdjointModel g S.nativeAdjoint.val
      ASDDomains.coefficientBasis (fun _ => 1) F j.val
  let F : ℕ → Tensor := fun n => (a n).val.val
  have hSmooth (n : ℕ) : SmoothTensor ASDAdjoint.AdjointModel (F n) := (a n).val.property.1
  have hMem (n : ℕ) (j : Fin 3) : MemLp (J (F n) j) 2 S.measure :=
    (a n).val.property.2 j
  have hAllProfiles (f : Tensor) (hf : SmoothTensor ASDAdjoint.AdjointModel f)
      (hj : ∀ j : Fin 3, MemLp (J f j) 2 S.measure) :
      (∀ z : Cyl e, ContDiffAt ℝ ∞ (coeff f z.1) z.2.val) ∧
      ∀ j : Fin 3, MemLp (profile f j) 2 (cylVol e) ∧
        eLpNorm (profile f j) 2 (cylVol e) ≤ eLpNorm (J f j) 2 S.measure := by
    have h := hProfiles e f hf hj fallback
    exact ⟨h.1,h.2.2⟩
  have hCoreProfiles (n : ℕ) := hAllProfiles (F n) (hSmooth n) (hMem n)
  let v : Fin 3 → ℕ → Lp Color 2 (cylVol e) := fun j n =>
    ((hCoreProfiles n).2 j).1.toLp (profile (F n) j)
  have hv (j : Fin 3) (n : ℕ) :
      (fun z => v j n z) =ᵐ[cylVol e] profile (F n) j := ((hCoreProfiles n).2 j).1.coeFn_toLp
  have hJRead (n : ℕ) (j : Fin 3) :
      (fun q => (ofCore (a n)).val j q) =ᵐ[S.measure] J (F n) j := (hMem n j).coeFn_toLp

  have hNegTensor (b : Tensor) : (-1 : ℝ) • b = -b := by
    change (fun q => (-1 : ℝ) • b q) = fun q => -b q
    funext q
    exact neg_one_smul ℝ (b q)
  have hAsAdd (f b : Tensor) : f - b = f + (-1 : ℝ) • b :=
    (sub_eq_add_neg f b).trans (congrArg (f + ·) (hNegTensor b).symm)
  have hSubSmooth (f b : Tensor) (hf : SmoothTensor ASDAdjoint.AdjointModel f)
      (hb : SmoothTensor ASDAdjoint.AdjointModel b) :
      SmoothTensor ASDAdjoint.AdjointModel (f-b) := by
    rw [hAsAdd f b]
    exact smooth_add E4 S.adjoint f ((-1 : ℝ) • b) hf (smooth_smul E4 S.adjoint b hb (-1))
  have hSubJet (f b : Tensor) (hf : SmoothTensor ASDAdjoint.AdjointModel f)
      (hb : SmoothTensor ASDAdjoint.AdjointModel b) (j : Fin 3) :
      J (f-b) j = J f j - J b j := by
    have h := weightedJet_add E4 S.adjoint g S.reference.val.val S.nativeAdjoint
      f ((-1 : ℝ) • b) hf (smooth_smul E4 S.adjoint b hb (-1)) j.val
    rw [weightedJet_smul E4 S.adjoint g S.reference.val.val S.nativeAdjoint
      b hb (-1) j.val] at h
    rw [hAsAdd f b]
    exact h.trans (by rw [neg_one_smul, sub_eq_add_neg])
  have hDiffMem (n m : ℕ) (j : Fin 3) : MemLp (J (F n - F m) j) 2 S.measure := by
    rw [hSubJet (F n) (F m) (hSmooth n) (hSmooth m) j]
    exact (hMem n j).sub (hMem m j)

  let positiveTime (t : ℝ) (ht : 1 < t) : Completion.PositiveTime :=
    ⟨t,lt_trans zero_lt_one ht⟩
  let point (p : E e) (s : Completion.PositiveTime) : P :=
    ASDGeometry.endPoint G e (p.val,s) (actual_boundary_input_off G e p s)
  let physical (f : Tensor) (q : P) : Color :=
    idColor (originalActualAdjointEndCoefficient E4 e q (f q 0))
  have hReadCoeff (f : Tensor) (p : E e) (t : ℝ) (ht : 1 < t) :
      coeff f p t = physical f (point p (positiveTime t ht)) := by
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    simp only [coeff,dite_eq_left ht0]
    change idColor (originalModelAdjointCoefficientRetraction
      (originalActualAdjointEndSection E4 e (fun q => f q 0) (p.val,positiveTime t ht))) = _
    rw [← original_actual_end_adjoint_coefficient_recovers_endSection
      E4 e (fun q => f q 0) (p.val,positiveTime t ht)
        (actual_boundary_input_off G e p (positiveTime t ht)),
      original_model_adjoint_coefficient_retraction_full_value]
  have hPhysicalSub (f b : Tensor) (q : P) :
      physical (f-b) q = physical f q - physical b q := by
    simp only [physical,← original_actual_adjoint_end_coefficient_linear_full_value]
    let L := originalActualAdjointEndCoefficientLinear E4 e q
    change idColor (L (f q 0 - b q 0)) = idColor (L (f q 0)) - idColor (L (b q 0))
    exact (congrArg idColor (L.map_sub _ _)).trans (idColor.map_sub _ _)
  have hProfileSub (n m : ℕ) (j : Fin 3) (z : Cyl e) :
      profile (F n - F m) j z = profile (F n) j z - profile (F m) j z := by
    have hVal : EqOn (coeff (F n-F m) z.1)
        (fun t => coeff (F n) z.1 t - coeff (F m) z.1 t) (Ioi 1) := by
      intro t ht
      exact (hReadCoeff (F n-F m) z.1 t ht).trans
        ((hPhysicalSub (F n) (F m) _).trans
          (congrArg₂ (· - ·) (hReadCoeff (F n) z.1 t ht).symm
            (hReadCoeff (F m) z.1 t ht).symm))
    have hDeriv := deriv_diff_on_positive_time hVal
      (fun t ht => (hCoreProfiles n).1 (z.1,⟨t,ht⟩))
      (fun t ht => (hCoreProfiles m).1 (z.1,⟨t,ht⟩)) z.2.property
    fin_cases j
    · exact hVal z.2.property
    · exact hDeriv.1
    · exact hDeriv.2
  run_tac liftM (recordBoundary "ACTUAL_CFC_AND_PROFILE_DIFFERENCES")

  have hNormBound (j : Fin 3) (p : Lp Color 2 (cylVol e))
      (r : Lp (JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 j.val) 2 S.measure)
      (f : Tensor) (hp : (fun z => p z) =ᵐ[cylVol e] profile f j)
      (hr : (fun q => r q) =ᵐ[S.measure] J f j)
      (hb : eLpNorm (profile f j) 2 (cylVol e) ≤ eLpNorm (J f j) 2 S.measure) :
      ‖p‖ ≤ ‖r‖ := by
    have h : eLpNorm (fun z => p z) 2 (cylVol e) ≤ eLpNorm (fun q => r q) 2 S.measure :=
      (le_of_eq (eLpNorm_congr_ae hp)).trans (hb.trans (le_of_eq (eLpNorm_congr_ae hr).symm))
    rw [Lp.norm_def,Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top r) h
  have hNorm (j : Fin 3) (n : ℕ) : ‖v j n‖ ≤ ‖(ofCore (a n)).val j‖ :=
    hNormBound j (v j n) ((ofCore (a n)).val j) (F n)
      (hv j n) (hJRead n j) ((hCoreProfiles n).2 j).2
  have hDiff (j : Fin 3) (n m : ℕ) :
      ‖v j n - v j m‖ ≤ ‖(ofCore (a n)).val j - (ofCore (a m)).val j‖ := by
    let r := (ofCore (a n)).val j - (ofCore (a m)).val j
    have hp : (fun z => (v j n - v j m) z) =ᵐ[cylVol e] profile (F n - F m) j := by
      filter_upwards [Lp.coeFn_sub (v j n) (v j m),hv j n,hv j m] with z hSub hn hm
      change (v j n - v j m) z = v j n z - v j m z at hSub
      rw [hSub,hn,hm,hProfileSub n m j z]
    have hr : (fun q => r q) =ᵐ[S.measure] J (F n - F m) j := by
      filter_upwards [Lp.coeFn_sub ((ofCore (a n)).val j) ((ofCore (a m)).val j),
        hJRead n j,hJRead m j] with q hSub hn hm
      change r q = (ofCore (a n)).val j q - (ofCore (a m)).val j q at hSub
      rw [hSub,hn,hm,hSubJet _ _ (hSmooth n) (hSmooth m) j]
      rfl
    have hPairProfiles := hAllProfiles (F n - F m)
      (hSubSmooth (F n) (F m) (hSmooth n) (hSmooth m)) (hDiffMem n m)
    exact hNormBound j (v j n-v j m) r (F n-F m) hp hr ((hPairProfiles.2 j).2)
  have hGlobalLimit (j : Fin 3) :
      Tendsto (fun n => (ofCore (a n)).val j) atTop (𝓝 (x.val j)) := by
    have hCont : Continuous (fun d : Sob => d.val j) :=
      (PiLp.continuous_apply 2 _ j).comp continuous_subtype_val
    exact (hCont.tendsto x).comp hX
  choose y hy using fun j : Fin 3 =>
    strong_limit_of_rank_contractions (hGlobalLimit j) (hNorm j) (hDiff j)
  refine ⟨v,y,hv,hDiff,hy,?_⟩
  run_tac liftM (recordBoundary "THREE_ACTUAL_STRONG_CYLINDER_LIMITS")

  let cfc (f : Tensor) := CovariantWeakSobolev.weightedTensor ASDAdjoint.AdjointModel g
    ASDDomains.coefficientBasis (fun _ => 1) f
  have hCoreZero (n : ℕ) :
      (fun q => (ofCore (a n)).val 0 q) =ᵐ[S.measure] cfc (F n) :=
    (hJRead n 0).trans (EventuallyEq.of_eq
      (original_zero_weighted_jet_eq_weighted_tensor
        E4 S.adjoint g S.reference.val.val S.nativeAdjoint (F n)))
  have hZero : (fun q => x.val 0 q) =ᵐ[S.measure] cfc normalize := by
    have hw : cfc T =ᵐ[S.measure] (fun q => S.weight q • x.val 0 q) := hPhys
    filter_upwards [hw] with q hq
    have hCFC : cfc normalize q = (S.weight q)⁻¹ • cfc T q :=
      original_tensor_variable_scalar_readout E4 S.adjoint g (fun p => (S.weight p)⁻¹) 0 T q
    change x.val 0 q = cfc normalize q
    rw [hCFC,show cfc T q = S.weight q • x.val 0 q from hq,
      inv_smul_smul₀ ((hWeight.1.2.1 q).1.ne')]
  obtain ⟨w,w₀,hw,_,hwt,hw₀,_,_⟩ :=
    OriginalASDScalarCompletionHasItsActualStrongEndRestriction.strong_limits_of_original_scalar_zero_jets_have_the_same_physical_end_values
      S hGeom region readTime hOpen hRegion hTime e F normalize
      (fun n => (ofCore (a n)).val 0) (x.val 0) hSmooth hCoreZero (hGlobalLimit 0) hZero
  let i : region e → P := Subtype.val
  let physVol := Measure.comap i (S.measure : Measure P)
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe (hOpen e).measurableSet
  have hm : Measurable (cyl e) := (cyl e).continuous.measurable
  have hPres : MeasurePreserving (cyl e) (cylVol e) physVol := by
    refine ⟨hm,hi.map_injective ?_⟩
    rw [Measure.map_map hi.measurable hm]
    change Measure.map (fun z : Cyl e => (cyl e z).val) (cylVol e) =
      Measure.map i (Measure.comap i S.measure)
    rw [hMap e,map_comap_subtype_coe (hOpen e).measurableSet S.measure]
  let pull : Lp Color 2 physVol → Lp Color 2 (cylVol e) :=
    Lp.compMeasurePreserving (cyl e) hPres
  have hPullRead (u : Lp Color 2 physVol) :
      (fun z => pull u z) =ᵐ[cylVol e] fun z => u (cyl e z) :=
    Lp.coeFn_compMeasurePreserving u hPres
  have hRankZeroRead (f : Tensor) (z : Cyl e) :
      profile f 0 z = physical f (cyl e z).val := by
    have he : (cyl e z).val = point z.1 (positiveTime z.2.val z.2.property) :=
      Subtype.ext (hChart e z)
    change coeff f z.1 z.2.val = _
    rw [he]
    exact hReadCoeff f z.1 z.2.val z.2.property
  have hwAE (n : ℕ) : (fun z => w n (cyl e z)) =ᵐ[cylVol e]
      fun z => physical (F n) (cyl e z).val := hPres.quasiMeasurePreserving.ae_eq_comp (hw n)
  have hSame (n : ℕ) : pull (w n) = v 0 n := by
    apply Lp.ext
    filter_upwards [hPullRead (w n),hwAE n,hv 0 n] with z hp hwz hz
    exact hp.trans (hwz.trans ((hRankZeroRead (F n) z).symm.trans hz.symm))
  have hwt' : Tendsto (v 0) atTop (𝓝 (pull w₀)) :=
    (((Lp.isometry_compMeasurePreserving (p := (2 : ℝ≥0∞)) hPres).continuous.tendsto w₀).comp hwt).congr
      hSame
  have hSameLimit : y 0 = pull w₀ := tendsto_nhds_unique (hy 0).1 hwt'
  rw [hSameLimit]
  exact (hPullRead w₀).trans (hPres.quasiMeasurePreserving.ae_eq_comp hw₀)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompletedScalarTimeJetsAreTheirActualStrongCylinderLimits
