import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthGraphReadsTheSameEndCutoffAndItsTimeProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthH1TimeProfilesSupplyTheSameFourProductWeakJets
import KnotHolonomy.ProofExecution20261113.OriginalASDArclengthSpaceTimeHasItsActualAmbientFourCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCutEndProfilesHaveTheirActualFourDimensionalWeakJets

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1271:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_11f77e3e34bc_B1271_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

section Internal

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false

private abbrev Ambient4 := KnotHolonomy.ProofContracts20261013.ModuliFourGeometry.Model 4
private abbrev ST := WithLp 2 (ℝ × Spatial)
private abbrev packST : ℝ × Spatial → ST := WithLp.toLp 2
private abbrev timeVol := (volume : Measure ℝ)
private abbrev spaceVol := (volume : Measure Spatial)
private abbrev ambientVol := (volume : Measure Ambient4)
private abbrev jointVol := timeVol.prod spaceVol
private abbrev JointLp := Lp ComplexForm 2 jointVol
private abbrev AmbientLp := Lp ComplexForm 2 ambientVol
private abbrev SpaceLp := EuclideanDerivatives.L2 Spatial ComplexForm

private abbrev dir3 (i : Fin 3) : Spatial := EuclideanSpace.single i (1 : ℝ)
private abbrev dir4 (i : Fin 4) : Ambient4 := EuclideanSpace.single i (1 : ℝ)
private abbrev packDir : Fin 4 → ST :=
  Fin.cases (packST (1,0)) (fun j => packST (0,dir3 j))

private def coordinateEquiv (E : ST ≃ₗᵢ[ℝ] Ambient4) : (ℝ × Spatial) ≃ᵐ Ambient4 :=
  (((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Spatial).symm).toHomeomorph.trans E.toHomeomorph).toMeasurableEquiv

private theorem actual_coordinate_preserves_measure
    (E : ST ≃ₗᵢ[ℝ] Ambient4)
    (hRaw : MeasurePreserving (WithLp.ofLp : ST → ℝ × Spatial) volume jointVol)
    (hE : MeasurePreserving E volume ambientVol) :
    MeasurePreserving (E ∘ packST) jointVol ambientVol := by
  let c := coordinateEquiv E
  have hInv : MeasurePreserving c.symm ambientVol jointVol :=
    hRaw.comp (hE.symm E.toMeasurableEquiv)
  exact hInv.symm c.symm

private theorem real_directional_pullback
    (E : ST ≃ₗᵢ[ℝ] Ambient4) (hDir : ∀ i : Fin 4, E (packDir i) = dir4 i)
    (ψ : Ambient4 → ComplexForm) (hψ : ContDiff ℝ ∞ ψ) (z : ST) (i : Fin 4) :
    fderiv ℝ (ψ ∘ E) z (packDir i) = fderiv ℝ ψ (E z) (dir4 i) := by
  have hψ' := (hψ.differentiable (by simp) (E z)).hasFDerivAt
  have hE := E.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := z)
  exact (congrArg (fun L : ST →L[ℝ] ComplexForm => L (packDir i)) (hψ'.comp z hE).fderiv).trans
    (congrArg (fderiv ℝ ψ (E z)) (hDir i))

private theorem original_inner_integrable (v : AmbientLp) (f : Ambient4 → ComplexForm)
    (hf : MemLp f 2 ambientVol) : Integrable (fun x => inner ℂ (v x) (f x)) ambientVol :=
  ((Lp.memLp v).norm.integrable_mul hf.norm).mono'
    ((Lp.aestronglyMeasurable v).inner hf.aestronglyMeasurable)
    (ae_of_all _ fun x => norm_inner_le_norm (v x) (f x))

private theorem ambient_push_read (c : (ℝ × Spatial) ≃ᵐ Ambient4)
    (hc : MeasurePreserving c jointVol ambientVol) (v : JointLp) :
    (fun p => Lp.compMeasurePreserving c.symm (hc.symm c) v (c p)) =ᵐ[jointVol] fun p => v p := by
  filter_upwards [hc.quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving v (hc.symm c))] with p hp
  exact hp.trans (congrArg v (c.symm_apply_apply p))

private theorem physical_pair_integral (c : (ℝ × Spatial) ≃ᵐ Ambient4)
    (hc : MeasurePreserving c jointVol ambientVol)
    (v : AmbientLp) (w : JointLp) (h : (fun p => v (c p)) =ᵐ[jointVol] fun p => w p)
    (ψ : Ambient4 → ComplexForm) :
    (∫ x, inner ℂ (v x) (ψ x) ∂ambientVol) =
      ∫ p, inner ℂ (w p) (ψ (c p)) ∂jointVol := by
  calc
    _ = ∫ p, inner ℂ (v (c p)) (ψ (c p)) ∂jointVol :=
      (hc.integral_comp' (fun x => inner ℂ (v x) (ψ x))).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h] with p hp
      rw [hp]

run_cmd recordBoundary "SAME_COORDINATE_MEASURE_AND_L2_READBACK_HELPERS"

private theorem profiles_to_original_ambient_jets
    (E : ST ≃ₗᵢ[ℝ] Ambient4)
    (hDir : ∀ i : Fin 4, E (packDir i) = dir4 i)
    (hPres : MeasurePreserving (E ∘ packST) jointVol ambientVol)
    (h : ℝ → SpatialH1) (ht : ℝ → SpaceLp)
    (hh : MemLp h 2 timeVol) (hHt : MemLp ht 2 timeVol)
    (hWeak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ t, φ t • ht t ∂timeVol) =
        -(∫ t, deriv φ t • EuclideanDerivatives.value (h t) ∂timeVol)) :
    let coord := E ∘ packST;
    ∃ (A : AmbientLp) (D : Fin 4 → AmbientLp),
      (∀ᵐ t ∂timeVol, (fun x : Spatial => A (coord (t,x))) =ᵐ[spaceVol]
        fun x => (EuclideanDerivatives.value (h t)) x) ∧
      (∀ᵐ t ∂timeVol, (fun x : Spatial => D 0 (coord (t,x))) =ᵐ[spaceVol]
        fun x => ht t x) ∧
      (∀ j : Fin 3, ∀ᵐ t ∂timeVol, (fun x : Spatial => D j.succ (coord (t,x))) =ᵐ[spaceVol]
        fun x => (EuclideanDerivatives.derivative (dir3 j) (h t)) x) ∧
      ∀ (ψ : Ambient4 → ComplexForm), ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ i : Fin 4,
        Integrable (fun x : Ambient4 => inner ℂ (D i x) (ψ x)) ambientVol ∧
        Integrable (fun x : Ambient4 => inner ℂ (A x) (fderiv ℝ ψ x (dir4 i))) ambientVol ∧
        (∫ x : Ambient4, inner ℂ (D i x) (ψ x) ∂ambientVol) =
          -(∫ x : Ambient4, inner ℂ (A x) (fderiv ℝ ψ x (dir4 i)) ∂ambientVol) := by
  intro coord
  obtain ⟨J,_,_,_,_,hJ⟩ :=
    OriginalASDArclengthH1TimeProfilesSupplyTheSameFourProductWeakJets.the_same_arclength_h1_time_values_have_all_four_product_weak_jets
  obtain ⟨hv,hd,hU,hUt,hUx,_,hProduct⟩ := hJ h ht hh hHt hWeak
  let u : JointLp := J (hv.toLp (fun t => EuclideanDerivatives.value (h t)))
  let ut : JointLp := J (hHt.toLp ht)
  let ux (j : Fin 3) : JointLp := J ((hd j).toLp (fun t => EuclideanDerivatives.derivative (dir3 j) (h t)))
  let jet : Fin 4 → JointLp := Fin.cases ut ux
  let c := coordinateEquiv E
  have hc : MeasurePreserving c jointVol ambientVol := hPres
  let push (v : JointLp) : AmbientLp := Lp.compMeasurePreserving c.symm (hc.symm c) v
  let A := push u
  let D (i : Fin 4) := push (jet i)
  have hRead (v : JointLp) :
      (fun p => push v (coord p)) =ᵐ[jointVol] fun p => v p :=
    ambient_push_read c hc v
  have hValue : ∀ᵐ t ∂timeVol, (fun x : Spatial => A (coord (t,x))) =ᵐ[spaceVol]
      fun x => (EuclideanDerivatives.value (h t)) x := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hRead u),hU] with t hp hu
    filter_upwards [hp,hu] with x h1 h2
    exact h1.trans h2
  have hTime : ∀ᵐ t ∂timeVol, (fun x : Spatial => D 0 (coord (t,x))) =ᵐ[spaceVol]
      fun x => ht t x := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hRead ut),hUt] with t hp hu
    filter_upwards [hp,hu] with x h1 h2
    exact h1.trans h2
  have hSpace (j : Fin 3) :
      ∀ᵐ t ∂timeVol, (fun x : Spatial => D j.succ (coord (t,x))) =ᵐ[spaceVol]
        fun x => (EuclideanDerivatives.derivative (dir3 j) (h t)) x := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hRead (ux j)),hUx j] with t hp hu
    filter_upwards [hp,hu] with x h1 h2
    exact h1.trans h2
  refine ⟨A,D,hValue,hTime,hSpace,?_⟩
  run_tac liftM (recordBoundary "ORIGINAL_B1268_ALL_FIVE_L2_SLICES_IN_AMBIENT_COORDINATES")
  intro ψ hψ hψK i
  let ψp : ST → ComplexForm := ψ ∘ E
  have hψp : ContDiff ℝ ∞ ψp := hψ.comp E.toContinuousLinearEquiv.contDiff
  have hψpK : HasCompactSupport ψp := hψK.comp_homeomorph E.toHomeomorph
  have hLp : MemLp ψ 2 ambientVol := hψ.continuous.memLp_of_hasCompactSupport hψK
  have hDψ : ContDiff ℝ ∞ (fun x => fderiv ℝ ψ x (dir4 i)) :=
    (hψ.fderiv_right (by simp)).clm_apply contDiff_const
  have hLp' : MemLp (fun x => fderiv ℝ ψ x (dir4 i)) 2 ambientVol :=
    hDψ.continuous.memLp_of_hasCompactSupport (hψK.fderiv_apply ℝ (dir4 i))
  refine ⟨original_inner_integrable (D i) ψ hLp,
    original_inner_integrable A (fun x => fderiv ℝ ψ x (dir4 i)) hLp',?_⟩
  have hCore (i : Fin 4) :
      (∫ p : ℝ × Spatial, inner ℂ (jet i p) (ψp (packST p)) ∂jointVol) =
        -(∫ p : ℝ × Spatial, inner ℂ (u p) (fderiv ℝ ψp (packST p) (packDir i)) ∂jointVol) := by
    have hp := hProduct ψp hψp hψpK
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hp.2.2.2.1
    · exact hp.2.2.2.2 j
  calc
    _ = ∫ p, inner ℂ (jet i p) (ψp (packST p)) ∂jointVol :=
      physical_pair_integral c hc (D i) (jet i) (hRead (jet i)) ψ
    _ = -(∫ p, inner ℂ (u p) (fderiv ℝ ψp (packST p) (packDir i)) ∂jointVol) := hCore i
    _ = -(∫ p, inner ℂ (u p) (fderiv ℝ ψ (c p) (dir4 i)) ∂jointVol) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with p
      exact congrArg (inner ℂ (u p)) (real_directional_pullback E hDir ψ hψ (packST p) i)
    _ = _ := congrArg Neg.neg
      (physical_pair_integral c hc A u (hRead u) (fun x => fderiv ℝ ψ x (dir4 i))).symm

end Internal

run_cmd recordBoundary "EXACT_AMBIENT_COMPLEX_WEAK_TESTS_AND_L2_READS"

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_same_cut_end_field_has_its_actual_four_ambient_weak_jets :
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
              let angle := fun t : ℝ => (Real.pi / 2) * Real.smoothTransition (t - 2);
              let far := Real.sin ∘ angle;
              let body := Real.cos ∘ angle;
              ∀ bodySlot : Bool,
                let θ := fun t : ℝ => if bodySlot then body t * far t else far t;
                let ht := fun t : ℝ => Read (θ t • ut t + deriv θ t • u t);
                ∃ (h : ℝ → SpatialH1),
                  MemLp h 2 dt ∧ MemLp ht 2 dt ∧
                  eLpNorm h 2 dt ≤ ENNReal.ofReal C * (eLpNorm u 2 dt + eLpNorm g 2 dt) ∧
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
  obtain ⟨C,Z,hC,hZ,hValues,hProfile,Read,hRead,hSlot⟩ :=
    OriginalASDArclengthGraphReadsTheSameEndCutoffAndItsTimeProduct.the_same_end_cutoff_arclength_H1_profile_has_its_actual_time_product
      K n hn ell z₀ b c R S hR0 hR hRS conn q hcompat beta hbeta hcollar chi hchi hchiRegion
  refine ⟨C,Z,hC,hZ,hValues,hProfile,?_⟩
  intro V dx dv Zst pack d3 d4
  obtain ⟨hRaw,E,hCoor,hDir,_,hE,_,_⟩ :=
    OriginalASDArclengthSpaceTimeHasItsActualAmbientFourCoordinates.the_actual_arclength_time_product_is_the_same_ambient_weak_jet_chart.{0}
  have hPres : MeasurePreserving (E ∘ pack) (dt.prod dx) dv :=
    actual_coordinate_preserves_measure E hRaw hE
  refine ⟨Read,E,(fun t x => hCoor (pack (t,x))),hPres,hRead,?_⟩
  run_tac liftM (recordBoundary "SAME_CHOSEN_B1269_SPATIAL_GRAPH_AND_ORIGINAL_B1267_COORDINATES")
  intro u g ut hu hg hut hGraph hWeak angle far body bodySlot θ ht
  obtain ⟨h,hh,hHt,hBound,hValuesSlot,hWeakSlot⟩ := hSlot u g ut hu hg hut hGraph hWeak bodySlot
  refine ⟨h,hh,hHt,hBound,hValuesSlot,hWeakSlot,?_⟩
  exact profiles_to_original_ambient_jets E hDir hPres h ht hh hHt hWeakSlot

run_cmd recordBoundary "ORIGINAL_TWO_CUTOFFS_AND_SAME_ALL_FOUR_WEAK_JETS"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCutEndProfilesHaveTheirActualFourDimensionalWeakJets
