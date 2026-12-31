import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs
import KnotHolonomy.ProofExecution20261113.OriginalASDEndStripProfilesHaveEveryUniformOrdinaryDerivative
import KnotHolonomy.ProofExecution20261113.OriginalASDFullAxisTimeProfilesHaveTheirLiteralHigherCovariantDerivatives

noncomputable section
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1481:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_eb9418871dc7_B1481_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private def scalarJet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Γ : V → V → V → V) (f : V → ℝ) : (k : ℕ) → V → (Fin k → V) → ℝ :=
  Nat.rec (motive := fun k => V → (Fin k → V) → ℝ)
    (fun x _ => f x) (fun k Jprev x v =>
      let tail := fun i : Fin k => v i.succ
      fderiv ℝ (fun y : V => Jprev y tail) x (v 0) -
        ∑ i : Fin k, Jprev x (Function.update tail i (Γ x (v 0) (tail i))))

private theorem scalarJet_eqOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Γ : V → V → V → V) {f g : V → ℝ} {O : Set V} (hO : IsOpen O) (hfg : EqOn f g O) :
    ∀ (k : ℕ) (x : V), x ∈ O → ∀ v : Fin k → V, scalarJet Γ f k x v = scalarJet Γ g k x v := by
  intro k
  induction k with
  | zero => exact fun x hx _ => hfg hx
  | succ k ih =>
    intro x hx v
    let tail (i : Fin k) := v i.succ
    have hgerm : (fun y => scalarJet Γ f k y tail) =ᶠ[𝓝 x] (fun y => scalarJet Γ g k y tail) := by
      filter_upwards [hO.mem_nhds hx] with y hy
      exact ih y hy tail
    change fderiv ℝ (fun y => scalarJet Γ f k y tail) x (v 0) -
        (∑ i : Fin k, scalarJet Γ f k x (Function.update tail i (Γ x (v 0) (tail i)))) =
      fderiv ℝ (fun y => scalarJet Γ g k y tail) x (v 0) -
        (∑ i : Fin k, scalarJet Γ g k x (Function.update tail i (Γ x (v 0) (tail i))))
    rw [hgerm.fderiv_eq]
    exact congrArg (fun s : ℝ => fderiv ℝ (fun y => scalarJet Γ g k y tail) x (v 0) - s)
      (Finset.sum_congr rfl (fun i _ => ih x hx (Function.update tail i (Γ x (v 0) (tail i)))))

private theorem scalarJet_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Γ : V → V → V → V) : ∀ (k : ℕ) (x : V) (v : Fin k → V),
      scalarJet Γ (fun _ => 0) k x v = 0 := by
  intro k
  induction k with
  | zero => intro x v; rfl
  | succ k ih =>
    intro x v
    let tail (i : Fin k) := v i.succ
    have hSection : (fun y => scalarJet Γ (fun _ => 0) k y tail) = fun _ => 0 :=
      funext (fun y => ih y tail)
    change fderiv ℝ (fun y => scalarJet Γ (fun _ => 0) k y tail) x (v 0) -
      (∑ i : Fin k, scalarJet Γ (fun _ => 0) k x (Function.update tail i (Γ x (v 0) (tail i)))) = 0
    rw [hSection, fderiv_const_apply]
    simp only [_root_.zero_apply, ih, Finset.sum_const_zero, sub_zero]

run_cmd recordBoundary "RECURSIVE_COVARIANT_JETS_AGREE_ON_OPEN_GERMS_AND_VANISH_FOR_ZERO"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_end_strip_cutoffs_have_supported_uniform_full_axis_covariant_jets :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  letI := G.ambientT2;
  letI := G.ambientSecondCountable;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let E := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let Time := Completion.PositiveTime;
  let A := fun m : ℕ => Icc ((3 / 2 : ℝ) + m) (3 + m);
  let B := fun m : ℕ => Ioo ((5 / 4 : ℝ) + m) (13 / 4 + m);
  let Am := fun e m => E e '' {z : UnitS3 × Time | z.2.val ∈ A m};
  let Bm := fun e m => E e '' {z : UnitS3 × Time | z.2.val ∈ B m};
  let height := actualCompletedHeight disk;
  let tr := Real.smoothTransition;
  let cut := fun t : ℝ => Real.sin ((Real.pi / 2) * tr (t - 2));
  let residual := fun t : ℝ => Real.cos ((Real.pi / 2) * tr (t - 2));
  let step := fun t : ℝ => tr (2 * (t - 3 / 2));
  let b := fun (m : ℕ) (t : ℝ) => step (t-m) - step (t-(m+1 : ℕ));
  let c := fun (p : Fin 2) (m : ℕ) (t : ℝ) => cut t ^ (p.val+1) * b m t;
  S.GeometryConditions →
  (∀ e m, IsCompact (Am e m) ∧ IsOpen (Bm e m) ∧ Am e m ⊆ Bm e m) ∧
  ∃ (endWeight : Bool → M → ℝ) (bodyWeight : M → ℝ) (localCut : Bool → Fin 2 → ℕ → M → ℝ),
    (∀ e, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (endWeight e)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ bodyWeight ∧ HasCompactSupport bodyWeight ∧
    (∀ e (z : UnitS3 × Time), endWeight e (E e z) = cut z.2.val ∧
      endWeight (!e) (E e z) = 0 ∧ bodyWeight (E e z) = residual z.2.val) ∧
    (∀ x ∉ Set.range (E false) ∪ Set.range (E true), bodyWeight x = 1 ∧ ∀ e, endWeight e x = 0) ∧
    (∀ e p m, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (localCut e p m) ∧
      HasCompactSupport (localCut e p m) ∧ tsupport (localCut e p m) ⊆ Am e m ∧
      (∀ x : M, 0 ≤ localCut e p m x ∧ localCut e p m x ≤ 1) ∧
      (∀ z : UnitS3 × Time, localCut e p m (E e z) = c p m z.2.val) ∧
      (∀ x ∉ Am e m, localCut e p m x = 0)) ∧
    (∀ e p x, HasSum (fun m : ℕ => localCut e p m x) (endWeight e x ^ (p.val+1))) ∧
    (∀ x : M, bodyWeight x ^ 2 +
      (∑' m, localCut false (1 : Fin 2) m x) + (∑' m, localCut true (1 : Fin 2) m x) = 1) ∧
    ∃ D : ℕ → ℝ,
      (∀ k, 0 < D k) ∧
      ∀ (s : Completion.Surface disk) (e : Bool),
        let C := S.atlas.charts s;
        let V := Model 4;
        let U := ASDGeometry.uniformizingSource G ν C.chart;
        let F := ASDGeometry.uniformizingMap G ν C.chart;
        let O := U ∩ F ⁻¹' (E e '' {p : UnitS3 × Time | 1 < p.2.val});
        let time := height ∘ F;
        ∃ gc : SmoothMetric (n := 4) V,
          let g := S.metricData.metric;
          let m := fun (x v w : V) =>
            gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)
              ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w);
          (∀ z : ASDAdjoint.OffAxisSource (G := G) ν C.chart, ∀ v w : V,
            m z.val v w = g.tensor (ASDAdjoint.coverPoint ν C.chart z)
              (ASDAdjoint.coverTangent ν C.chart z v) (ASDAdjoint.coverTangent ν C.chart z w)) ∧
          ∀ (p : Fin 2) (a : ℕ),
            let lift := (localCut e p a) ∘ F;
            let J := Nat.rec (motive := fun k => V → (Fin k → V) → ℝ)
              (fun x _ => lift x) (fun k Jprev x v =>
                let tail := fun i : Fin k => v i.succ;
                fderiv ℝ (fun y : V => Jprev y tail) x (v 0) -
                  ∑ i : Fin k, Jprev x
                    (Function.update tail i (originalCoverChristoffelLinear gc x (v 0) (tail i))));
            ContDiffOn ℝ ∞ lift U ∧
            (∀ d : ℤ, Set.EqOn (lift ∘ ASDAdjoint.deckCoordinates ν d) lift U) ∧
            (∀ (k : ℕ) (x : V), x ∈ O → ∀ v : Fin k → V,
              J k x v = iteratedDeriv k (c p a) (time x) * ∏ i, fderiv ℝ time x (v i)) ∧
            ∀ (k : ℕ) (x : V), x ∈ U → ∀ v : Fin k → V,
              (F x ∉ Am e a → J k x v = 0) ∧
              |J k x v| ≤ D k * ∏ i, Real.sqrt (m x (v i) (v i))
:= by
  classical
  intro K disk ν omega S G M
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro E Time A B Am Bm height tr cut residual step b c hGeom
  obtain ⟨hBand,endWeight,bodyWeight,localCut,hEndSmooth,hBodySmooth,hBodyCompact,hAtEnd,hOutside,
      hLocal,hSum,hSquares,hLift⟩ :=
    OriginalASDPhysicalEndStripsHaveTheirLiteralSmoothCutoffs.the_same_original_end_strip_profiles_have_actual_full_axis_cutoffs_and_sum_to_the_original_weights
      S hGeom
  obtain ⟨_,hProfileSmooth,_,_,_,_,hOrdinary,_,_⟩ :=
    OriginalASDEndStripProfilesHaveEveryUniformOrdinaryDerivative.the_actual_end_strip_and_plateau_profiles_have_uniform_supported_derivatives_at_every_finite_order
  choose D hD hDerivBound using hOrdinary
  run_tac liftM (recordBoundary "ACTUAL_SIMULTANEOUS_CUTOFFS_AND_ORDER_ONLY_PROFILE_BOUNDS")
  refine ⟨hBand,endWeight,bodyWeight,localCut,hEndSmooth,hBodySmooth,hBodyCompact,hAtEnd,hOutside,
    hLocal,hSum,hSquares,D,hD,?_⟩
  intro s e C V U F O time
  obtain ⟨gc,hMetric,hOpenO,_,_,_,hTimeJet⟩ :=
    OriginalASDFullAxisTimeProfilesHaveTheirLiteralHigherCovariantDerivatives.the_same_original_parallel_time_has_its_literal_all_order_profile_jets_on_the_full_axis
      S hGeom s e
  refine ⟨gc,?_⟩
  intro g m
  refine ⟨hMetric,?_⟩
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hF : ContinuousOn F U :=
    C.chart.chart.continuousOn.comp (ASDGeometry.normalUniformizingCoordinates_continuous ν).continuousOn
      (fun _ hx => hx)
  intro p a lift J
  obtain ⟨_,_,hSmooth,hOn,hVan,hDeck⟩ := hLift s e p a
  let Γ : V → V → V → V := fun x v w => originalCoverChristoffelLinear gc x v w
  have hOnProfile (k : ℕ) (x : V) (hx : x ∈ O) (v : Fin k → V) :
      J k x v = scalarJet Γ (c p a ∘ time) k x v :=
    scalarJet_eqOn Γ hOpenO hOn k x hx v
  have hCutoffInsideEnd (x : V) (hx : x ∈ U) (hIn : F x ∈ Am e a) : x ∈ O := by
    obtain ⟨z,hz,hImage⟩ := hIn
    have hLower : (3/2 : ℝ) + (a : ℝ) ≤ z.2.val := hz.1
    have hEarly : (1 : ℝ) < z.2.val := by linarith [Nat.cast_nonneg (α := ℝ) a]
    exact ⟨hx,z,hEarly,hImage⟩
  let W : Set V := U ∩ F ⁻¹' (Am e a)ᶜ
  have hW : IsOpen W := hF.isOpen_inter_preimage hU (hBand e a).1.isClosed.isOpen_compl
  have hGermZero : EqOn lift (fun _ => 0) W := fun x hx => hVan x hx.1 hx.2
  have hZero (k : ℕ) (x : V) (hx : x ∈ U) (v : Fin k → V) (hOut : F x ∉ Am e a) :
      J k x v = 0 :=
    (scalarJet_eqOn Γ hW hGermZero k x ⟨hx,hOut⟩ v).trans (scalarJet_zero Γ k x v)
  run_tac liftM (recordBoundary "SAME_CUTOFF_PROFILE_ON_ACTUAL_END_AND_ZERO_GERM_OUTSIDE_ITS_COMPACT_STRIP")
  have hLocalJet (k : ℕ) (x : V) (hx : x ∈ O) (v : Fin k → V) :
      J k x v = iteratedDeriv k (c p a) (time x) * ∏ i, fderiv ℝ time x (v i) ∧
      |J k x v| ≤ |iteratedDeriv k (c p a) (time x)| * ∏ i, Real.sqrt (m x (v i) (v i)) := by
    rw [hOnProfile k x hx v]
    exact hTimeJet (c p a) (hProfileSmooth p a) k x hx v
  refine ⟨hSmooth,hDeck,fun k x hx v => (hLocalJet k x hx v).1,?_⟩
  intro k x hx v
  refine ⟨hZero k x hx v,?_⟩
  have hProdNonneg : 0 ≤ ∏ i, Real.sqrt (m x (v i) (v i)) :=
    Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)
  by_cases hxo : x ∈ O
  · exact (hLocalJet k x hxo v).2.trans
      (mul_le_mul_of_nonneg_right (hDerivBound k k le_rfl p a (time x)).1 hProdNonneg)
  · rw [hZero k x hx v (fun hIn => hxo (hCutoffInsideEnd x hx hIn)), abs_zero]
    exact mul_nonneg (hD k).le hProdNonneg

run_cmd recordBoundary "SAME_ORIGINAL_STRIP_CUTOFFS_HAVE_SUPPORTED_UNIFORM_ALL_ORDER_JETS"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsHaveUniformFullAxisCovariantJets
