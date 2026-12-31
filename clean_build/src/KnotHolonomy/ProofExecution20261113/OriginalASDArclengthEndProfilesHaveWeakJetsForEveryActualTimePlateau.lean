import KnotHolonomy.ProofExecution20261113.OriginalASDCutEndProfilesHaveTheirActualFourDimensionalWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthGraphReadsTheSameEndCutoffAndItsTimeProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthH1TimeProfilesSupplyTheSameFourProductWeakJets

noncomputable section
open KnotHolonomy.ProofExecution20261021 KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

open KnotHolonomy.FullContracts20261013 KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.EuclideanDirac KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian KnotHolonomy.Dots.Development.SingularAnalysis.SU2OneForm
open scoped SchwartzMap LineDeriv

namespace KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndProfilesHaveWeakJetsForEveryActualTimePlateau

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1303:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_41da5cc34089_B1303_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

-- Reuse the general time product and ambient packing proved in the pinned parents.
local elab "timePlateau1269% " key:str : term => do
  let mod := "KnotHolonomy.ProofExecution20261113.OriginalASDArclengthGraphReadsTheSameEndCutoffAndItsTimeProduct".toName
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore mod (mod.str key.getString))

local elab "ambientPack1271% " key:str : term => do
  let mod := "KnotHolonomy.ProofExecution20261113.OriginalASDCutEndProfilesHaveTheirActualFourDimensionalWeakJets".toName
  Lean.Meta.mkConstWithFreshMVarLevels (Lean.mkPrivateNameCore mod (mod.str key.getString))

private theorem same_coordinate_directions
    (E : WithLp 2 (ℝ × Spatial) ≃ₗᵢ[ℝ] KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4)
    (hCoord : ∀ (t : ℝ) (x : Spatial),
      (E (WithLp.toLp 2 (t,x))).ofLp 0 = t ∧
        ∀ j : Fin 3, (E (WithLp.toLp 2 (t,x))).ofLp j.succ = x.ofLp j) :
    ∀ i : Fin 4, E (Fin.cases (WithLp.toLp 2 ((1 : ℝ),(0 : Spatial)))
      (fun j => WithLp.toLp 2 ((0 : ℝ),EuclideanSpace.single j (1 : ℝ))) i) =
        EuclideanSpace.single i (1 : ℝ) := by
  have hTime (t : ℝ) (x : Spatial) := (hCoord t x).1
  have hSpace (t : ℝ) (x : Spatial) (j : Fin 3) := (hCoord t x).2 j
  intro i
  apply PiLp.ext
  intro k
  refine Fin.cases ?_ (fun j => ?_) i
  · refine Fin.cases ?_ (fun l => ?_) k
    · simp [hTime]
    · simp [hSpace]
  · refine Fin.cases ?_ (fun l => ?_) k
    · simp [hTime]
    · simp [hSpace]

run_cmd recordBoundary "SAME_SELECTED_TIME_FIRST_DIRECTION_MAP"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
set_option synthInstance.maxHeartbeats 380000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedTactic false in
theorem the_same_end_field_has_its_four_ambient_weak_jets_for_any_bounded_smooth_time_cut :
∀ (K : Representative) (n : ℕ) (hn : n ≠ 0)
  (ell : ℕ) (z₀ : Circle) (b : Complement K) (c : Circle) (R S : ℝ),
  0 < R → ∀ hR : R ≤ innerRadius K, R ≤ S →
  ∀ (conn : KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection K),
    let A := conn.val;
    let hA := conn.property.1;
    let hreg := conn.property.2;
    ∀ (q : ℚ), (n : ℝ) * (q : ℝ) = (ell : ℝ) →
    ∀ (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
      (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
        (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2)),
      NativeCollarNormalForm K A (q : ℝ) beta S →
      ∀ (chi : 𝓢(Spatial, ℝ)), HasCompactSupport (chi : Spatial → ℝ) →
        tsupport chi ⊆ tubeArclengthSpatialRegion K c R →
        let hν : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn;
        let Hn := FixedCone.H K (n : ℝ);
        let Graph := (maximalHessian K hν z₀ A hA hreg).graph;
        let dt := (volume : Measure ℝ);
        let U := wholeRegularCoverL2Map K hn ell z₀ b hR;
        let B := regularLongitudeMultiplier K R beta hbeta (nativeLongitudeBound K beta hbeta)
          (nativeLongitudeBound_spec K beta hbeta);
        let Rloc := fun v : Hn => complexifyRealL2 (regularArclengthL2 K c R (U v));
        let G := fun v w : Hn => complexifyRealL2 (regularArclengthL2 K c R (U w - B (U v)));
        let L := realSchwartz chi;
        letI : NormedSpace ℝ SpatialH1 := NormedSpace.restrictScalars ℝ ℂ SpatialH1;
        ∃ (C : ℝ) (Z : Graph →L[ℝ] SpatialH1),
          0 < C ∧ ‖Z‖ ≤ C ∧
          (∀ p : Graph, EuclideanDerivatives.value (Z p) = schwartzL2Product L (Rloc p.val.1) ∧
            spatialH1Operator (Z p) = schwartzL2Product L (G p.val.1 p.val.2) +
              cutoffCommutator L (Rloc p.val.1)) ∧
          (∀ (u g : ℝ → Hn), MemLp u 2 dt → MemLp g 2 dt →
            (∀ᵐ t ∂dt, (u t,g t) ∈ Graph) →
            ∃ p : ℝ → Graph,
              MemLp p 2 dt ∧ (∀ᵐ t ∂dt, (p t).val = (u t,g t)) ∧
              MemLp (fun t => Z (p t)) 2 dt ∧
              eLpNorm (fun t => Z (p t)) 2 dt ≤ ENNReal.ofReal C * (eLpNorm u 2 dt + eLpNorm g 2 dt) ∧
              ∀ᵐ t ∂dt,
                EuclideanDerivatives.value (Z (p t)) = schwartzL2Product L (Rloc (u t)) ∧
                spatialH1Operator (Z (p t)) = schwartzL2Product L (G (u t) (g t)) +
                  cutoffCommutator L (Rloc (u t))) ∧
          let V := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4;
          let dx := (volume : Measure Spatial);
          let dv := (volume : Measure V);
          let Zst := WithLp 2 (ℝ × Spatial);
          let pack : ℝ × Spatial → Zst := WithLp.toLp 2;
          let d3 := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ);
          let d4 := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
          ∃ (Read : Hn →L[ℝ] SpatialL2) (E : Zst ≃ₗᵢ[ℝ] V),
            let coord := E ∘ pack;
            (∀ (t : ℝ) (x : Spatial), (coord (t,x)).ofLp 0 = t ∧
              ∀ j : Fin 3, (coord (t,x)).ofLp j.succ = x.ofLp j) ∧
            MeasurePreserving coord (dt.prod dx) dv ∧
            (∀ a : Hn, Read a = schwartzL2Product L (Rloc a)) ∧
            ∀ (u g ut : ℝ → Hn),
              MemLp u 2 dt → MemLp g 2 dt → MemLp ut 2 dt →
              (∀ᵐ t ∂dt, (u t,g t) ∈ Graph) →
              (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
                (∫ t : ℝ, φ t • ut t ∂dt) = -(∫ t : ℝ, deriv φ t • u t ∂dt)) →
              ∀ (θ : ℝ → ℝ), ContDiff ℝ ∞ θ →
                (∃ Cθ : ℝ, 0 ≤ Cθ ∧ ∀ t, |θ t| ≤ Cθ ∧ |deriv θ t| ≤ Cθ) →
                let ht := fun t : ℝ => Read (θ t • ut t + deriv θ t • u t);
                ∃ (h : ℝ → SpatialH1),
                  MemLp h 2 dt ∧ MemLp ht 2 dt ∧
                  (∀ Cθ : ℝ, 0 ≤ Cθ → (∀ t, |θ t| ≤ Cθ) →
                    eLpNorm h 2 dt ≤ ENNReal.ofReal (C * Cθ) * (eLpNorm u 2 dt + eLpNorm g 2 dt)) ∧
                  (∀ᵐ t ∂dt, EuclideanDerivatives.value (h t) = θ t • Read (u t) ∧
                    spatialH1Operator (h t) =
                      θ t • (schwartzL2Product L (G (u t) (g t)) + cutoffCommutator L (Rloc (u t)))) ∧
                  (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
                    (∫ t : ℝ, φ t • ht t ∂dt) =
                      -(∫ t : ℝ, deriv φ t • EuclideanDerivatives.value (h t) ∂dt)) ∧
                  let H4 := Lp ComplexForm 2 dv;
                  ∃ (A : H4) (D : Fin 4 → H4),
                    (∀ᵐ t ∂dt, (fun x : Spatial => A (coord (t,x))) =ᵐ[dx]
                      fun x => (EuclideanDerivatives.value (h t)) x) ∧
                    (∀ᵐ t ∂dt, (fun x : Spatial => D 0 (coord (t,x))) =ᵐ[dx]
                      fun x => ht t x) ∧
                    (∀ j : Fin 3, ∀ᵐ t ∂dt,
                      (fun x : Spatial => D j.succ (coord (t,x))) =ᵐ[dx]
                        fun x => (EuclideanDerivatives.derivative (d3 j) (h t)) x) ∧
                    ∀ (ψ : V → ComplexForm), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                      ∀ i : Fin 4,
                        Integrable (fun x : V => inner ℂ (D i x) (ψ x)) dv ∧
                        Integrable (fun x : V => inner ℂ (A x) (fderiv ℝ ψ x (d4 i))) dv ∧
                        (∫ x : V, inner ℂ (D i x) (ψ x) ∂dv) =
                          -(∫ x : V, inner ℂ (A x) (fderiv ℝ ψ x (d4 i)) ∂dv) := by
  intro K n hn ell z₀ b c R S hR0 hR hRS conn A hA hreg q hcompat beta hbeta hcollar
    chi hchi hchiRegion hν Hn Graph dt U B Rloc G L
  letI : NormedSpace ℝ SpatialH1 := NormedSpace.restrictScalars ℝ ℂ SpatialH1
  obtain ⟨C,Z,hC,hZ,hValues,hProfile,hChart⟩ :=
    OriginalASDCutEndProfilesHaveTheirActualFourDimensionalWeakJets.the_same_cut_end_field_has_its_actual_four_ambient_weak_jets
      K n hn ell z₀ b c R S hR0 hR hRS conn q hcompat beta hbeta hcollar chi hchi hchiRegion
  refine ⟨C,Z,hC,hZ,hValues,hProfile,?_⟩
  intro V dx dv Zst pack d3 d4
  obtain ⟨Read,E,hCoord,hPres,hRead,_⟩ := hChart
  refine ⟨Read,E,hCoord,hPres,hRead,?_⟩
  have hDir := same_coordinate_directions E hCoord
  run_tac liftM (recordBoundary "ORIGINAL_B1271_GRAPH_READ_COORDINATES_AND_BOUND")
  intro u g ut hu hg hut hGraph hWeak θ hθ hBounds ht
  obtain ⟨M,_hM,hBound⟩ := hBounds
  obtain ⟨p,_hp,_hpPair,hpL,hpNorm,hpRead⟩ := hProfile u g hu hg hGraph
  let h₀ : ℝ → SpatialH1 := fun t => Z (p t)
  let h : ℝ → SpatialH1 := fun t => θ t • h₀ t
  let uCut : ℝ → Hn := fun t => θ t • u t
  let derivativeCut : ℝ → Hn := fun t => θ t • ut t + deriv θ t • u t
  have hh : MemLp h 2 dt :=
    ((timePlateau1269% "bounded_scalar_mul") hpL hθ.continuous M (fun t => (hBound t).1)).1
  have huCut : MemLp uCut 2 dt :=
    ((timePlateau1269% "bounded_scalar_mul") hu hθ.continuous M (fun t => (hBound t).1)).1
  have hDerivativeCut : MemLp derivativeCut 2 dt :=
    (((timePlateau1269% "bounded_scalar_mul") hut hθ.continuous M (fun t => (hBound t).1)).1).add
      (((timePlateau1269% "bounded_scalar_mul") hu (hθ.continuous_deriv (by simp))
        M (fun t => (hBound t).2)).1)
  have hHt : MemLp ht 2 dt := Read.comp_memLp' hDerivativeCut
  have hNorm (Cθ : ℝ) (_hCθ : 0 ≤ Cθ) (hCθBound : ∀ t, |θ t| ≤ Cθ) :
      eLpNorm h 2 dt ≤ ENNReal.ofReal (C * Cθ) * (eLpNorm u 2 dt + eLpNorm g 2 dt) := by
    have hScaled : eLpNorm h 2 dt ≤ ENNReal.ofReal Cθ * eLpNorm h₀ 2 dt :=
      ((timePlateau1269% "bounded_scalar_mul") hpL hθ.continuous Cθ hCθBound).2
    refine hScaled.trans ((mul_le_mul_of_nonneg_left hpNorm zero_le).trans_eq ?_)
    rw [← mul_assoc, mul_comm (ENNReal.ofReal Cθ) (ENNReal.ofReal C), ← ENNReal.ofReal_mul hC.le]
  have hValueSmul (r : ℝ) (x : SpatialH1) :
      EuclideanDerivatives.value (r • x) = r • EuclideanDerivatives.value x :=
    (EuclideanDerivatives.value.restrictScalars ℝ).map_smul r x
  have hOperatorSmul (r : ℝ) (x : SpatialH1) :
      spatialH1Operator (r • x) = r • spatialH1Operator x :=
    (spatialH1Operator.restrictScalars ℝ).map_smul r x
  have hExact : ∀ᵐ t ∂dt, EuclideanDerivatives.value (h t) = θ t • Read (u t) ∧
      spatialH1Operator (h t) =
        θ t • (schwartzL2Product L (G (u t) (g t)) + cutoffCommutator L (Rloc (u t))) := by
    filter_upwards [hpRead] with t hR
    change EuclideanDerivatives.value (θ t • Z (p t)) = θ t • Read (u t) ∧
      spatialH1Operator (θ t • Z (p t)) = _
    rw [hValueSmul,hOperatorSmul,hR.1,hR.2,← hRead]
    exact ⟨rfl,rfl⟩
  run_tac liftM (recordBoundary "SAME_GRAPH_PROFILE_UNDER_EVERY_ADMISSIBLE_TIME_BOUND")
  have hTime (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
      (∫ t : ℝ, φ t • ht t ∂dt) =
        -(∫ t : ℝ, deriv φ t • EuclideanDerivatives.value (h t) ∂dt) := by
    have hProd : (∫ t : ℝ, φ t • derivativeCut t ∂dt) =
        -(∫ t : ℝ, deriv φ t • uCut t ∂dt) :=
      (timePlateau1269% "temporal_cutoff_product") u ut hu hut hWeak θ hθ φ hφ hφc
    have hReadProd :=
      (timePlateau1269% "temporal_identity_read") Read huCut hDerivativeCut φ hφ hφc hProd
    have hIntegral : (∫ t : ℝ, deriv φ t • Read (uCut t) ∂dt) =
        ∫ t : ℝ, deriv φ t • EuclideanDerivatives.value (h t) ∂dt := by
      apply integral_congr_ae
      filter_upwards [hExact] with t he
      change deriv φ t • Read (θ t • u t) = deriv φ t • EuclideanDerivatives.value (h t)
      rw [map_smul, he.1]
    rw [hIntegral] at hReadProd
    exact hReadProd
  run_tac liftM (recordBoundary "ORIGINAL_B1269_PRODUCT_RULE_FOR_THE_GIVEN_TIME_CUT")
  refine ⟨h,hh,hHt,hNorm,hExact,hTime,?_⟩
  exact (ambientPack1271% "profiles_to_original_ambient_jets") E hDir hPres h ht hh hHt hTime

run_cmd recordBoundary "SAME_B1268_MEASURED_FOUR_WEAK_JETS_WITH_ORIGINAL_COORDINATES"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDArclengthEndProfilesHaveWeakJetsForEveryActualTimePlateau
