import KnotHolonomy.ProofExecution20261113.OriginalASDActualHessianDifferenceUsesItsSmoothRealCoordinateCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalConnectionIncrementsHaveTheirSameUnweightedNormalizedWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedHessianDifferenceCancelsReciprocalCartanGrowth
import KnotHolonomy.ProofExecution20261113.OriginalASDLiteralCutoffCartanHasTheSameSmoothFullCoverRead
import KnotHolonomy.ProofExecution20261113.OriginalASDNormalizedCartanCorrectionHasAllItsSameWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothFullCoverFieldsSupplyTheirSameMeasuredOrderedJets
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.ProofExecution20261113 Module
namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanColumnDifferenceHasItsActualWeightedWeakJets

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1453:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_20a813c8d635_B1453_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem massEstimate {m t K D : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hle : m ≤ K * t) :
    D * (m + m ^ 2) ≤ (D * (K + K ^ 2)) * (t + t ^ 2) := by
  have hsq : m ^ 2 ≤ (K * t) ^ 2 := pow_le_pow_left₀ hm hle _
  have hcross : 0 ≤ K * t ^ 2 + K ^ 2 * t :=
    add_nonneg (mul_nonneg hK (sq_nonneg t)) (mul_nonneg (sq_nonneg K) ht)
  apply (mul_le_mul_of_nonneg_left (add_le_add hle hsq) hD).trans
  calc
    D * (K * t + (K * t) ^ 2) ≤
        D * (K * t + (K * t) ^ 2 + (K * t ^ 2 + K ^ 2 * t)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hcross) hD
    _ = _ := by ring

private theorem pull_restricted_ae {V : Type} [MeasurableSpace V]
    {O B : Set V} (hO : MeasurableSet O) {μ : Measure V} {p : V → Prop}
    (hp : ∀ᵐ x ∂μ.restrict B, p x) :
    ∀ᵐ z : O ∂(μ.comap (Subtype.val : O → V)).restrict (Subtype.val ⁻¹' B), p z.val := by
  let inc : O → V := Subtype.val
  have hi := MeasurableEmbedding.subtype_coe hO
  have hmap : Measure.map inc ((μ.comap inc).restrict (inc ⁻¹' B)) ≤ μ.restrict B := by
    rw [← hi.comap_restrict, hi.map_comap]
    exact Measure.restrict_le_self
  exact hi.ae_map_iff.mp (hp.filter_mono (ae_mono hmap))

private def conjugateOperators {A F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (forward : A →L[ℝ] F) (backward : F →L[ℝ] A) :
    (A →L[ℝ] A) →L[ℝ] (F →L[ℝ] F) := by
  let pre : (A →L[ℝ] A) →L[ℝ] (F →L[ℝ] A) :=
    ContinuousLinearMap.flip (ContinuousLinearMap.compL ℝ F A A) backward
  let post : (F →L[ℝ] A) →L[ℝ] (F →L[ℝ] F) :=
    ContinuousLinearMap.compL ℝ F A F forward
  exact post.comp pre

run_cmd recordBoundary "BASIC_ESTIMATES_READY"

set_option linter.unusedVariables false in
set_option linter.style.haveILetI false in
theorem the_actual_cartan_column_difference_has_its_exact_normalized_high_weak_jet :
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
  let Aref := S.reference.val.val;
  let g := S.metricData.metric;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  0 < ν → S.GeometryConditions → 4 ≤ S.order →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ q : P, 0 < S.weight q) →
  let cyl := UnitS3 × Completion.PositiveTime;
  let em := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let off := fun e z => em e z ∉ Set.range (Completion.surfaceMap disk);
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
    (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
    (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ ζ : ASDAdjoint.CovariantTensor E 0,
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
        (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber E))) (region false) →
      (∀ q ∈ region false, ‖ζ q 0‖ = 1 ∧ ∀ v : TangentSpace (𝓡 4) q,
        CovariantSobolev.jetAt ad g Dref.val ζ 1 q (fun _ => v) = 0) →
      let χ : P → ℝ := by
        classical
        exact fun q => if q ∈ region false then Real.smoothTransition (readTime false q-2) else 0;
      let cR : ASDAdjoint.CovariantTensor E 0 := fun q => χ q • ζ q;
      ∀ s : Completion.Surface disk,
        let C := S.atlas.charts s;
        let V := Model 4;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let Off := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
        let pc := fun z : Off => ASDAdjoint.coverPoint ν C.chart z;
        let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ ad));
        let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
        let vol := (volume : Measure V);
        let openBox : Set V := {x | ∀ i : Fin 4, x.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
        let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
        let δ := fun (i : Fin 4) (f : V → F) x => fderiv ℝ f x (dir i);
        let Test := fun (B : Set V) (v : V → F) =>
          ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ B;
        let Weak := fun (B : Set V) (m : ℕ) (jets : List (Fin 4) → Lp F 2 (vol.restrict B)) =>
          ∀ (word : List (Fin 4)) (i : Fin 4), word.length < m → ∀ v, Test B v →
            (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂(vol.restrict B)) =
              -(∫ x : V, inner ℝ (jets word x) (δ i v x) ∂(vol.restrict B));
        ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
          (∀ z : Off, w z.val = S.weight (pc z)) →
        ∀ (q₀ : P) (x₀ : V) (R r₁ r₂ : ℝ), 0 < r₂ → r₂ < r₁ → r₁ < R →
          let ec := originalComplementAdaptedChart G C.chart q₀;
          Metric.closedBall x₀ R ⊆ U ∩ openBox →
          (∀ z : Off, z.val ∈ Metric.closedBall x₀ R → pc z ∈ ec.target) →
          let innerBall := Metric.ball x₀ r₂;
          let innerFlat := vol.restrict innerBall;
          let flatOff := (vol.comap (Subtype.val : Off → V)).restrict (Subtype.val ⁻¹' innerBall);
          let Jet := ASDDomains.JetSpace S.measure 1 S.order;
          let Native := ASDDomains.SobolevJetSet E J S.atlas g S.measure Aref Dref 1 S.order;
          let Sob := ASDDomains.Sobolev E J S.atlas g S.measure Aref Dref 1 S.order;
          ∀ (X : Submodule ℝ Jet), (X : Set Jet) = Native →
          ∀ m : ℕ, m+1 ≤ S.order → ∃ D > (0 : ℝ),
            ∀ (aH : Sob) (aRef : ASDAdjoint.CovariantTensor E 1),
              ASDDomains.PhysicalRealization E J S.atlas g S.measure Aref Dref 1 S.order S.weight aH aRef →
              let Ac := ASDAdjoint.addToConnection E Aref aRef;
              ∀ (DA : ASDAdjoint.NativeAdjointConnection E J Ac) (_model : ASDAdjoint.ModelIdentification),
                let ΔA := scalarNativeDeltaCore E J g Ac DA;
                let Δref := scalarNativeDeltaCore E J g Aref Dref;
                ∃ out : List (Fin 4) → Lp F 2 innerFlat,
                  Weak innerBall m out ∧
                  (fun z : Off => out [] z.val) =ᵐ[flatOff] (fun z => e (C.fiberIsometry z
                    (((S.weight (pc z))⁻¹) • (ΔA cR (pc z) 0 - Δref cR (pc z) 0)))) ∧
                  ∀ (k : ℕ) (i : Fin k → Fin 4), k ≤ m →
                    ‖out (List.ofFn i)‖ ≤ D * (‖aH.val‖ + ‖aH.val‖^2) := by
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
  intro E J Aref g Dref ad hν hGeom hOrder hWeight hWeightPos cyl em off
    region readTime hOpen hDisj hRegion hTime ζ hζSmooth hζ χ cR
  obtain ⟨_, _, _, _, _, hLift⟩ :=
    OriginalASDLiteralCutoffCartanHasTheSameSmoothFullCoverRead.the_original_cutoff_cartan_and_its_weighted_normalization_lift_smoothly_on_the_same_cover
      S hGeom region readTime hOpen hDisj hRegion hTime ζ hζSmooth hζ
  obtain ⟨steps, _, hProfiles, hCut, _, _, _, hCartan⟩ :=
    OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column
      S hGeom region readTime hOpen hDisj hRegion hTime
  let Λ : Completion.Ambient disk → ℝ := steps false 2
  have hTwo : (1 : ℝ) < 2 := by norm_num
  have hCutSupport : tsupport (fun q : P => Λ q.val) ⊆ region false :=
    (hCut false 2 hTwo).2.1
  have hΛRead (q : P) : Λ q.val = χ q := by
    by_cases hq : q ∈ region false
    · obtain ⟨z,hz,hzt,hVal⟩ := (hRegion false q).mp hq
      have hqVal : em false z = q.val := congrArg Subtype.val hVal
      have ht : readTime false q = z.2.val := hVal ▸ hTime false z hz hzt
      change Λ q.val = if q ∈ region false then Real.smoothTransition (readTime false q - 2) else 0
      rw [ite_eq_left hq, ht, ← hqVal]
      exact (hProfiles false 2 hTwo).2.1 z
    · change Λ q.val = if q ∈ region false then Real.smoothTransition (readTime false q - 2) else 0
      rw [ite_eq_right hq]
      exact image_eq_zero_of_notMem_tsupport (f := fun p : P => Λ p.val)
        (fun hs => hq (hCutSupport hs))
  have hPar (q : P) (hq : q ∈ region false) (i : Fin 4) :
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q ![CovariantSobolev.tangentFrame q i] = 0 := by
    have hvec : ![CovariantSobolev.tangentFrame q i] =
        (fun _ : Fin 1 => CovariantSobolev.tangentFrame q i) := by
      funext j
      fin_cases j
      rfl
    exact (congrArg (fun vs : Fin 1 → TangentSpace (𝓡 4) q =>
      CovariantSobolev.jetAt ad g Dref.val ζ 1 q vs) hvec).trans ((hζ q hq).2 _)
  have hCR : CovariantSobolev.SmoothTensor ad cR := by
    have hs : CovariantSobolev.SmoothTensor ad (fun q : P => Λ q.val • ζ q) :=
      (hCartan ζ hζSmooth hPar).1
    rw [show (fun q : P => Λ q.val • ζ q) = cR by
      funext q
      change Λ q.val • ζ q = χ q • ζ q
      rw [hΛRead]] at hs
    exact hs
  let T : ASDAdjoint.CovariantTensor E 0 := fun q => (S.weight q)⁻¹ • cR q
  have hTSmooth : CovariantSobolev.SmoothTensor ad T :=
    original_smooth_scalar_mul_tensor E J (fun q => (S.weight q)⁻¹)
      (hWeight.inv₀ fun q => (hWeightPos q).ne') 0 cR hCR
  have hRecover : (fun q : P => S.weight q • T q) = cR := by
    funext q
    change S.weight q • (S.weight q)⁻¹ • cR q = cR q
    rw [smul_smul, mul_inv_cancel₀ (hWeightPos q).ne', one_smul]
  intro s C V U Off pc F e vol openBox dir δ Test Weak w hw hwPos hwRead
    q₀ x₀ R r₁ r₂ hr₂ hr₂₁ hr₁R ec hclose hTarget innerBall innerFlat flatOff
    Jet Native Sob X hX m hm
  have hU : IsOpen U := C.uniformizing_open
  have hOff : IsOpen Off := C.offAxis_open
  have hR : 0 < R := hr₂.trans (hr₂₁.trans hr₁R)
  have hCloseU : Metric.closedBall x₀ R ⊆ U := fun _ hx => (hclose hx).1
  obtain ⟨u, hu, _, _, _, _, hWeighted⟩ := hLift s
  obtain ⟨hθF, hθread⟩ := hWeighted w hw hwPos hwRead
  let θF : V → F := fun x => (w x)⁻¹ • u x
  let θ : V → ad := e.symm ∘ θF
  have hθ : ContDiffOn ℝ ∞ θ U :=
    e.symm.toContinuousLinearMap.contDiff.comp_contDiffOn hθF
  have hθnative (z : Off) : θ z.val = C.fiberIsometry z (T (pc z) 0) := by
    change e.symm (θF z.val) = _
    rw [show θF z.val = _ from hθread z, e.symm_apply_apply]
    rfl
  have hθeq : e ∘ θ = θF := funext fun _ => e.apply_symm_apply _
  obtain ⟨Bc, gc, hBc, _, _, hGeometry⟩ :=
    OriginalASDActualHessianDifferenceUsesItsSmoothRealCoordinateCoefficients.the_same_original_hessian_difference_is_the_literal_real_coordinate_formula_with_smooth_fixed_coefficients
      S hGeom hWeight s
  obtain ⟨hInv, hΓ, _, H, _, hAlpha⟩ := hGeometry w hw hwPos hwRead
  let gram (x : V) : Matrix (Fin 4) (Fin 4) ℝ := fun i j =>
    gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j))
  let ginv (i j : Fin 4) (x : V) := (@Inv.inv _ Matrix.inv (gram x)) i j
  let Γ (i j k : Fin 4) (x : V) := (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k
  let drift (i : Fin 4) (x : V) := (w x)⁻¹ * fderiv ℝ w x (dir i)
  let conj : (ad →L[ℝ] ad) →L[ℝ] (F →L[ℝ] F) :=
    conjugateOperators
      (LinearIsometry.toContinuousLinearMap e.toLinearIsometry)
      (LinearIsometry.toContinuousLinearMap e.symm.toLinearIsometry)
  let B0 (i : Fin 4) (x : V) := conj (Bc x (dir i))
  have hConjId : conj (ContinuousLinearMap.id ℝ ad) = ContinuousLinearMap.id ℝ F := by
    apply ContinuousLinearMap.ext
    intro v
    change e (e.symm v) = v
    exact e.apply_symm_apply v
  have hB0 (i : Fin 4) : ContDiffOn ℝ ∞ (B0 i) U :=
    conj.contDiff.comp_contDiffOn (hBc.1.clm_apply contDiffOn_const)
  have hDrift (i : Fin 4) : ContDiffOn ℝ ∞ (drift i) U :=
    (hw.inv fun x hx => (hwPos x hx).ne').mul
      ((hw.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
  let outer := Metric.ball x₀ R
  let outerFlat := vol.restrict outer
  have hInnerOut : innerFlat ≤ outerFlat :=
    Measure.restrict_mono_set _ (Metric.ball_subset_ball (hr₂₁.le.trans hr₁R.le))
  let d := Module.finrank ℝ ad
  obtain ⟨uJet, hUread, hUweak, _⟩ :=
    OriginalASDSmoothFullCoverFieldsSupplyTheirSameMeasuredOrderedJets.every_smooth_field_on_the_original_full_cover_ball_has_its_own_ordered_L2_weak_jets
      d U x₀ R hU hR hCloseU u hu
  have hUW : Weak outer (m+1) uJet := by
    intro word i _ v hv
    exact hUweak word i v hv.1 hv.2.1 hv.2.2
  obtain ⟨Dweak, hDweak, hWeakApply⟩ :=
    OriginalASDNormalizedCartanCorrectionHasAllItsSameWeakJets.the_weight_cancelled_cartan_correction_has_the_actual_ordered_weak_jets
      d U x₀ R r₁ r₂ hU hr₂ hr₂₁ hr₁R hclose ginv B0 Γ w drift
        hInv hB0 hΓ hw hDrift H u hu S.order m hOrder hm uJet hUW
        (hUread []) (fun i => hUread [i])
  obtain ⟨Dα, hDα, hαNorm⟩ :=
    OriginalASDPhysicalConnectionIncrementsHaveTheirSameUnweightedNormalizedWeakJets.the_normalized_four_actual_connection_increments_have_all_the_same_weak_jets
      S hν hGeom hWeightPos s w hw hwRead q₀ x₀ R hR hCloseU hTarget S.order X hX
  let Kbound := 1 + ∑ j : Fin 4, ∑ n : Fin (S.order + 1), ∑ i : Fin n.val → Fin 4, Dα
  have hKsum : 0 ≤ ∑ j : Fin 4, ∑ n : Fin (S.order + 1), ∑ i : Fin n.val → Fin 4, Dα :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun i _ => hDα.le
  have hK : 0 < Kbound := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right hKsum)
  refine ⟨Dweak * (Kbound + Kbound^2),
    mul_pos hDweak (add_pos_of_pos_of_nonneg hK (sq_nonneg _)), ?_⟩
  intro aH aRef hPhysical Ac DA model ΔA Δref
  obtain ⟨α, hα, hαread, hNative⟩ := hAlpha aRef DA model
  obtain ⟨aJet, hAzWeak, hAzRead, hAzBound⟩ :=
    hαNorm aH aRef hPhysical α hα hαread
  obtain ⟨out, hOutWeak, hOutZero, hOutBound⟩ := hWeakApply aJet hAzWeak
  let αF (i : Fin 4) : V → F := e ∘ α i
  let aN (i : Fin 4) (x : V) := (w x)⁻¹ • αF i x
  have hANsm (i : Fin 4) : ContDiffOn ℝ ∞ (aN i) Off :=
    ((hw.inv fun x hx => (hwPos x hx).ne').mono (fun _ hz => hz.1)).smul
      (e.toContinuousLinearMap.contDiff.comp_contDiffOn (hα i))
  let val (a : Fin 4 → F) (da : Fin 4 → Fin 4 → F) (x : V) : F :=
    -(∑ i : Fin 4, ∑ j : Fin 4, (ginv i j x) •
      (H (a i) (δ j u x) + H (a j) (δ i u x) + H (da i j) (u x) +
        (drift i x) • H (a j) (u x) + B0 i x (H (a j) (u x)) +
        H (a i) (B0 j x (u x)) + (w x) • H (a i) (H (a j) (u x)) -
        ∑ k : Fin 4, (Γ i j k x) • H (a k) (u x)))
  let normVal := fun x => val (fun i => aN i x) (fun i j => δ i (aN j) x) x
  have hTermEq (z : Off) : e (C.fiberIsometry z
      (((S.weight (pc z))⁻¹) • (ΔA cR (pc z) 0 - Δref cR (pc z) 0))) = normVal z.val := by
    let x : V := z.val
    have hx : x ∈ U := z.property.1
    have hZero : w x ≠ 0 := (hwPos x hx).ne'
    have hwd := hw.differentiableOn (by simp) x hx |>.differentiableAt (hU.mem_nhds hx)
    have hud := hu.differentiableOn (by simp) x hx |>.differentiableAt (hU.mem_nhds hx)
    have had (i : Fin 4) := (hANsm i).differentiableOn (by simp) x z.property
      |>.differentiableAt (hOff.mem_nhds z.property)
    have hαGerm (i : Fin 4) : αF i =ᶠ[𝓝 x] fun y => w y • aN i y := by
      filter_upwards [hU.mem_nhds hx] with y hy
      change αF i y = w y • ((w y)⁻¹ • αF i y)
      rw [smul_smul, mul_inv_cancel₀ (hwPos y hy).ne', one_smul]
    have hαval (i : Fin 4) : αF i x = w x • aN i x := (hαGerm i).eq_of_nhds
    have hαder (i j : Fin 4) : δ i (αF j) x = δ i (fun y => w y • aN j y) x :=
      congrArg (fun L : V →L[ℝ] F => L (dir i)) (hαGerm j).fderiv_eq
    have hBF (i : Fin 4) :
        e.toContinuousLinearMap.comp
          ((Bc x (dir i) + drift i x • ContinuousLinearMap.id ℝ ad).comp
            e.symm.toContinuousLinearMap) =
        B0 i x + drift i x • ContinuousLinearMap.id ℝ F := by
      change conj (Bc x (dir i) + drift i x • ContinuousLinearMap.id ℝ ad) = _
      rw [map_add, map_smul, hConjId]
    have hCoord := hNative T hTSmooth θ hθ hθnative z
    have hCancel :=
      (OriginalASDWeightedHessianDifferenceCancelsReciprocalCartanGrowth.the_cartan_hessian_difference_uses_the_same_normalized_connection_and_no_inverse_weight
        d x w aN u hZero hwd had hud H (fun i => B0 i x) (fun i j k => Γ i j k x)
        (fun i j => ginv i j x)).2
    change
      e (C.fiberIsometry z (((S.weight (pc z))⁻¹) •
        (ΔA (fun q => S.weight q • T q) (pc z) 0 -
          Δref (fun q => S.weight q • T q) (pc z) 0))) =
        -(∑ i : Fin 4, ∑ j : Fin 4, (ginv i j x) •
          (H (αF i x) (δ j (e ∘ θ) x) + H (αF j x) (δ i (e ∘ θ) x) +
            H (δ i (αF j) x) ((e ∘ θ) x) +
            (e.toContinuousLinearMap.comp ((Bc x (dir i) +
              drift i x • ContinuousLinearMap.id ℝ ad).comp e.symm.toContinuousLinearMap))
                (H (αF j x) ((e ∘ θ) x)) +
            H (αF i x) ((e.toContinuousLinearMap.comp ((Bc x (dir j) +
              drift j x • ContinuousLinearMap.id ℝ ad).comp e.symm.toContinuousLinearMap))
                ((e ∘ θ) x)) +
            H (αF i x) (H (αF j x) ((e ∘ θ) x)) -
            ∑ k : Fin 4, (Γ i j k x) • H (αF k x) ((e ∘ θ) x))) at hCoord
    rw [hRecover] at hCoord
    rw [hCoord]
    simp only [hθeq, hBF, hαval, hαder]
    exact hCancel
  have hA0 : ∀ᵐ x ∂outerFlat, ∀ i, aJet i [] x = aN i x :=
    ae_all_iff.2 fun i => (hAzRead i [] (Nat.zero_le _)).1
  have hA1 : ∀ᵐ x ∂outerFlat, ∀ i j, aJet j [i] x = δ i (aN j) x :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => (hAzRead j [i] (by simpa using hOrder.trans' (by decide : 1 ≤ 4))).1
  have hOutRead : ∀ᵐ x ∂innerFlat, out [] x = normVal x := by
    filter_upwards [hOutZero, hA0.filter_mono (ae_mono hInnerOut),
      hA1.filter_mono (ae_mono hInnerOut)] with x hx h0 h1
    change out [] x = val (fun i => aJet i [] x) (fun i j => aJet j [i] x) x at hx
    have heq0 : (fun i => aJet i [] x) = (fun i => aN i x) := funext h0
    have heq1 : (fun i j => aJet j [i] x) = (fun i j => δ i (aN j) x) :=
      funext (fun i => funext (h1 i))
    exact hx.trans (congrArg₂ (fun a da => val a da x) heq0 heq1)
  have hOutOff : ∀ᵐ z : Off ∂flatOff, out [] z.val = normVal z.val :=
    pull_restricted_ae hOff.measurableSet hOutRead
  refine ⟨out, hOutWeak, ?_, ?_⟩
  · filter_upwards [hOutOff] with z hz
    exact hz.trans (hTermEq z).symm
  · intro k i hk
    let massA := ∑ j : Fin 4, ∑ n : Fin (S.order + 1), ∑ f : Fin n.val → Fin 4,
      ‖aJet j (List.ofFn f)‖
    have hmass : 0 ≤ massA :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun f _ => norm_nonneg _
    have hUpper : massA ≤ Kbound * ‖aH.val‖ := calc
      _ ≤ ∑ j : Fin 4, ∑ n : Fin (S.order + 1), ∑ f : Fin n.val → Fin 4, Dα * ‖aH.val‖ :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun n _ =>
          Finset.sum_le_sum fun f _ => hAzBound j n.val f (Nat.le_of_lt_succ n.isLt)
      _ = (∑ j : Fin 4, ∑ n : Fin (S.order + 1), ∑ f : Fin n.val → Fin 4, Dα) * ‖aH.val‖ := by
        simp only [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    exact (hOutBound k i hk).trans
      (massEstimate hmass (norm_nonneg _) hK.le hDweak.le hUpper)

run_cmd recordBoundary "EXACT_HIGH_JET_ASSEMBLED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDSameCartanColumnDifferenceHasItsActualWeightedWeakJets
