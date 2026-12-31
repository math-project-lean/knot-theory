import KnotHolonomy.ProofExecution20261113.OriginalASDActualInhomogeneousWeakEquationEntersItsNormalizedRegularChart
import KnotHolonomy.ProofExecution20261113.OriginalASDLocalInhomogeneousEquationReturnsTheSameUnweightedScalarJet
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedScalarConnectionHasItsRegularCoordinateOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularWeakSolutionGainsTwoOrdersOnItsSameChart

universe u


private theorem restrict_l2_read {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F]
    {μ ν : Measure X} (hν : ν ≤ μ) (v : Lp F 2 μ) :
    ∃ w : Lp F 2 ν, (fun x => w x) =ᵐ[ν] (fun x => v x) ∧ ‖w‖ ≤ ‖v‖ := by
  have hv := (Lp.memLp v).mono_measure hν
  refine ⟨hv.toLp _, hv.coeFn_toLp, ?_⟩
  simp only [Lp.norm_def, eLpNorm_congr_ae hv.coeFn_toLp]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top v) (eLpNorm_mono_measure _ hν)

private theorem directional_tsupport_subset {V F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : V → F) (d : V) : tsupport (fun x => fderiv ℝ v x d) ⊆ tsupport v := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  apply hx
  change (fderiv ℝ v x) d = 0
  simp [fderiv_of_notMem_tsupport ℝ hn]

private theorem weighted_ball_restrict {V : Type*} [MeasurableSpace V]
    (μ : Measure V) {W O : Set V} (hO : MeasurableSet O) (hOW : O ⊆ W)
    (w : V → ℝ≥0∞) :
    ((μ.restrict W).withDensity w).restrict O = (μ.restrict O).withDensity w := by
  rw [restrict_withDensity hO, Measure.restrict_restrict hO, inter_eq_left.mpr hOW]

private theorem integral_restrict_eq_of_zero_outside {V : Type*} [MeasurableSpace V]
    (μ : Measure V) {O : Set V} (hO : MeasurableSet O) (f : V → ℝ)
    (hzero : ∀ x ∉ O, f x = 0) :
    (∫ x, f x ∂(μ.restrict O)) = ∫ x, f x ∂μ := by
  rw [← integral_indicator hO]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ O
    · simp [hx]
    · simp [hx, hzero x hx]

theorem the_same_original_solution_and_source_give_the_actual_regular_chart_higher_weak_jets :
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
    let g := S.metricData.metric;
    let ad := ASDAdjoint.AdjointModel;
    S.GeometryConditions →
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
    (∀ p : P, 0 < S.weight p) →
    let AAdj := ASDAdjoint.Fiber E;
    let Tan := TangentSpace (𝓡 4) (M := P);
    let AdjMap := ad →L[ℝ] ad;
    let TanMap := Model 4 →L[ℝ] Model 4;
    (∀ a : P, @Measurable P AdjMap (borel P) (borel AdjMap)
      (fun q => ((trivializationAt ad AAdj q).continuousLinearMapAt ℝ q).comp
        ((trivializationAt ad AAdj a).symmL ℝ q))) →
    (∀ a : P, @Measurable P TanMap (borel P) (borel TanMap)
      (fun q => ((trivializationAt (Model 4) Tan a).continuousLinearMapAt ℝ q).comp
        ((trivializationAt (Model 4) Tan q).symmL ℝ q))) →
    let μ := S.measure;
    let φ := S.weight;
    let Tensor := ASDAdjoint.CovariantTensor E 0;
    ∀ (Aactual : ASDConfiguration.SmoothSU2Connection E)
      (DA : ASDAdjoint.NativeAdjointConnection E J Aactual.val.val),
    let Δ := scalarNativeDeltaCore E J g Aactual.val.val DA;
    let adjTest := fun (v : Tensor) (p : P) =>
      φ p • Δ (fun q => (φ q)⁻¹ • v q) p;
    let coef := fun (T : Tensor) (p : P) =>
      CFCMetricReadout.originalTensorReadout (V := AAdj) (p := 0)
        ad g p ASDDomains.coefficientBasis (T p);
    let Test := fun (O : Set P) (v : Tensor) =>
      CovariantSobolev.SmoothTensor ad v ∧
      ∃ Kc : Set P, IsCompact Kc ∧ Kc ⊆ O ∧ ∀ p : P, p ∉ Kc → v p = 0;
    ∀ a : P,
      let V := Model 4;
      let Mat := Matrix (Fin 4) (Fin 4) ℝ;
      let I0 := TensorHSReadout.Index 4 ASDDomains.coefficientDimension 0;
      let W0 := EuclideanSpace ℝ I0;
      let r := Fintype.card I0;
      let A := EuclideanSpace ℝ (Fin r);
      let c := extChartAt (𝓡 4) a;
      let U := AdjointTensorChartReadout.chartDomain E J a;
      let read0 := AdjointTensorChartReadout.localReadout E J (p := 0) g a (stdOrthonormalBasis ℝ ad);
      let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
      let box : Set V := {z | ∀ i : Fin 4, z.ofLp i ∈ Set.Ioo (-Real.pi) Real.pi};
      ∃ (L : V ≃L[ℝ] V) (R : W0 ≃ₗᵢ[ℝ] A) (Uhat : Set V),
        let coord := fun x : V => c a + L x;
        let jac := |LinearMap.det L.toLinearEquiv.toLinearMap|;
        let ρ := fun x : V => jac * AdjointCoordinateDensity.density G g a (coord x);
        let phat := fun x : V => φ (c.symm (coord x));
        let phys := ((volume : Measure V).restrict Uhat).withDensity (fun x => ENNReal.ofReal (ρ x));
        IsOpen Uhat ∧ (0 : V) ∈ Uhat ∧ IsCompact (closure Uhat) ∧
        closure Uhat ⊆ (coord ⁻¹' U) ∩ box ∧
        ContDiffOn ℝ ∞ ρ Uhat ∧ (∀ x ∈ Uhat, 0 < ρ x) ∧
        ContDiffOn ℝ ∞ phat Uhat ∧ (∀ x ∈ Uhat, 0 < phat x) ∧
        Measure.map (fun x : V => c.symm (coord x)) phys =
          μ.restrict (c.source ∩ c ⁻¹' (coord '' Uhat)) ∧
        ∃ (gram : V → Mat) (lower : Fin 4 → V → A →L[ℝ] A) (zero : V → A →L[ℝ] A),
          ContDiffOn ℝ ∞ gram Uhat ∧ (∀ x ∈ Uhat, (gram x).PosDef) ∧ gram 0 = 1 ∧
          (∀ i, ContDiffOn ℝ ∞ (lower i) Uhat) ∧ ContDiffOn ℝ ∞ zero Uhat ∧
          let Pcover := fun (f : V → A) (x : V) =>
            -(∑ i : Fin 4, ∑ j : Fin 4,
              ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
                fderiv ℝ (fun y => fderiv ℝ f y (d j)) x (d i)) +
            (∑ i : Fin 4, lower i x (fderiv ℝ f x (d i))) + zero x (f x);
          (∀ T : Tensor, CovariantSobolev.SmoothTensor ad T → ∀ x ∈ Uhat,
            Pcover (fun y => R (read0 T (coord y))) x =
              phat x • R (read0 (Δ (fun q => (φ q)⁻¹ • T q)) (coord x))) ∧
          let Ω := c.source ∩ c ⁻¹' (coord '' Uhat);
          IsOpen Ω ∧
          ∃ radius : ℝ, 0 < radius ∧ Metric.closedBall (0 : V) radius ⊆ Uhat ∧
            ∀ rout : ℝ, 0 < rout → rout < radius →
            let outer := Metric.ball (0 : V) rout;
            let innerBall := Metric.ball (0 : V) (rout / 2);
            let outerFlat := (volume : Measure V).restrict outer;
            let innerFlat := (volume : Measure V).restrict innerBall;
            let outerPhys := outerFlat.withDensity (fun x => ENNReal.ofReal (ρ x));
            let deriv := fun (f : V → A) (i : Fin 4) x => fderiv ℝ f x (d i);
            let LocalTest := fun (O : Set V) (v : V → A) =>
              ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ O;
            ∀ k : ℕ, ∃ Creg > (0 : ℝ),
          ∀ (u f : Tensor), MemLp (coef u) 2 μ → MemLp (coef f) 2 μ →
            (∀ v : Tensor, Test Ω v →
              MemLp (coef v) 2 μ ∧ MemLp (coef (adjTest v)) 2 μ ∧
              (∫ p : P, inner ℝ (coef u p) (coef (adjTest v) p) ∂(Measure.restrict μ Ω)) =
                ∫ p : P, inner ℝ (coef f p) (coef v p) ∂(Measure.restrict μ Ω)) →
            ∃ (uG fG : Lp A 2 phys),
              (fun x : V => uG x) =ᵐ[phys] (fun x => R (read0 u (coord x))) ∧
              (fun x : V => fG x) =ᵐ[phys] (fun x => R (read0 f (coord x))) ∧
              eLpNorm (fun x : V => uG x) 2 phys = eLpNorm (coef u) 2 (μ.restrict Ω) ∧
              eLpNorm (fun x : V => fG x) 2 phys = eLpNorm (coef f) 2 (μ.restrict Ω) ∧
              (∀ v : V → A, ContDiff ℝ ∞ v → HasCompactSupport v → tsupport v ⊆ Uhat →
                Integrable (fun x : V => inner ℝ (uG x) (Pcover v x)) phys ∧
                Integrable (fun x : V => inner ℝ (fG x) (v x)) phys ∧
                (∫ x : V, inner ℝ (uG x) (Pcover v x) ∂phys) =
                  ∫ x : V, inner ℝ (fG x) (v x) ∂phys) ∧
              ∃ uB fB : Lp A 2 outerPhys,
                (fun x : V => uB x) =ᵐ[outerPhys] (fun x => uG x) ∧
                (fun x : V => fB x) =ᵐ[outerPhys] (fun x => fG x) ∧
                ‖uB‖ ≤ ‖uG‖ ∧ ‖fB‖ ≤ ‖fG‖ ∧
                (∀ v, LocalTest outer v →
                  (∫ x : V, inner ℝ (uB x) (Pcover v x) ∂outerPhys) =
                    ∫ x : V, inner ℝ (fB x) (v x) ∂outerPhys) ∧
                ∀ source : List (Fin 4) → Lp A 2 outerFlat,
                  (fun x : V => source [] x) =ᵐ[outerFlat] (fun x => fB x) →
                  (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k → ∀ v, LocalTest outer v →
                    (∫ x : V, inner ℝ (source (i :: word) x) (v x) ∂outerFlat) =
                      -(∫ x : V, inner ℝ (source word x) (deriv v i x) ∂outerFlat)) →
                  ∃ jets : List (Fin 4) → Lp A 2 innerFlat,
                    (fun x : V => jets [] x) =ᵐ[innerFlat] (fun x => uB x) ∧
                    (∀ (word : List (Fin 4)) (i : Fin 4), word.length < k + 2 → ∀ v, LocalTest innerBall v →
                      (∫ x : V, inner ℝ (jets (i :: word) x) (v x) ∂innerFlat) =
                        -(∫ x : V, inner ℝ (jets word x) (deriv v i x) ∂innerFlat)) ∧
                    ∀ (m : ℕ) (i : Fin m → Fin 4), m ≤ k + 2 →
                      ‖jets (List.ofFn i)‖ ≤ Creg * (‖uG‖ + ‖fG‖ +
                        ∑ j : Fin (k + 1), ∑ a : Fin j.val → Fin 4, ‖source (List.ofFn a)‖) := by
  intro K disk ν omega S G P E J g ad hgeom hweight hpositive AAdj Tan AdjMap TanMap hAdj hTan
    μ φ Tensor Aactual DA Δ adjTest coef Test a V Mat I0 W0 r A c U read0 d box
  obtain ⟨L, R, Uhat, hchart⟩ :=
    OriginalASDActualInhomogeneousWeakEquationEntersItsNormalizedRegularChart.the_same_original_scalar_solution_and_its_source_enter_the_actual_normalized_regular_chart
      S hgeom hweight hpositive hAdj hTan Aactual DA a
  dsimp only at hchart
  obtain ⟨hUopen, hUzero, hUcompact, hUclose, hρsmooth, hρpos, hφsmooth, hφpos, hmap,
    gram, lower, zero, hgramsmooth, hgrampos, hgram0, hlowersmooth, hzerosmooth,
    hoperator, hΩopen, hread⟩ := hchart
  refine ⟨L, R, Uhat, ?_⟩
  intro coord jac ρ phat phys
  refine ⟨hUopen, hUzero, hUcompact, hUclose, hρsmooth, hρpos, hφsmooth, hφpos, hmap,
    gram, lower, zero, hgramsmooth, hgrampos, hgram0, hlowersmooth, hzerosmooth, ?_⟩
  intro Pcover
  refine ⟨hoperator, ?_⟩
  intro Ω
  refine ⟨hΩopen, ?_⟩
  have hUbox : Uhat ⊆ box := fun _ hx => (hUclose (subset_closure hx)).2
  obtain ⟨radius, hrad, hclosed, hregular⟩ :=
    OriginalASDLocalInhomogeneousEquationReturnsTheSameUnweightedScalarJet.the_same_actual_local_scalar_solution_has_its_unweighted_ordered_jets
      r Uhat (0 : V) hUopen hUzero hUbox gram lower zero ρ
      hgramsmooth hgrampos hgram0 hlowersmooth hzerosmooth hρsmooth hρpos
  refine ⟨radius, hrad, hclosed, ?_⟩
  intro rout hrout hlt outer innerBall outerFlat innerFlat outerPhys deriv LocalTest k
  have hOuter : outer ⊆ Uhat :=
    ((Metric.ball_subset_ball hlt.le).trans Metric.ball_subset_closedBall).trans hclosed
  have hmeas : MeasurableSet outer := Metric.isOpen_ball.measurableSet
  have hmeasure : phys.restrict outer = outerPhys :=
    weighted_ball_restrict volume hmeas hOuter (fun x => ENNReal.ofReal (ρ x))
  have hle : outerPhys ≤ phys := hmeasure ▸ Measure.restrict_le_self
  obtain ⟨Creg, hCreg, hgain⟩ := hregular rout hrout hlt k
  refine ⟨Creg, hCreg, ?_⟩
  intro u f hu hf hweak
  obtain ⟨uG, fG, huG, hfG, hunorm, hfnorm, hglobal⟩ := hread u f hu hf hweak
  refine ⟨uG, fG, huG, hfG, hunorm, hfnorm, hglobal, ?_⟩
  obtain ⟨uB, huB, hubound⟩ := restrict_l2_read hle uG
  obtain ⟨fB, hfB, hfbound⟩ := restrict_l2_read hle fG
  have hlocal (v : V → A) (hv : LocalTest outer v) :
      (∫ x : V, inner ℝ (uB x) (Pcover v x) ∂outerPhys) =
        ∫ x : V, inner ℝ (fB x) (v x) ∂outerPhys := by
    obtain ⟨hvsmooth, hvcompact, hvsupport⟩ := hv
    have hvzero : ∀ x ∉ outer, v x = 0 :=
      fun x hx => Function.notMem_support.mp (fun h => hx (hvsupport (subset_tsupport v h)))
    have hPzero (x : V) (hx : x ∉ outer) : Pcover v x = 0 := by
      have hvx : x ∉ tsupport v := fun h => hx (hvsupport h)
      have hd : fderiv ℝ v x = 0 := fderiv_of_notMem_tsupport ℝ hvx
      have hdd (j : Fin 4) : fderiv ℝ (fun y => fderiv ℝ v y (d j)) x = 0 :=
        fderiv_of_notMem_tsupport ℝ (fun h => hvx (directional_tsupport_subset v (d j) h))
      simp [Pcover, hvzero x hx, hd, hdd]
    have hUeq : (∫ x : V, inner ℝ (uG x) (Pcover v x) ∂outerPhys) =
        ∫ x : V, inner ℝ (uG x) (Pcover v x) ∂phys := by
      rw [← hmeasure]
      apply integral_restrict_eq_of_zero_outside phys hmeas
      intro x hx
      rw [hPzero x hx, inner_zero_right]
    have hFeq : (∫ x : V, inner ℝ (fG x) (v x) ∂outerPhys) =
        ∫ x : V, inner ℝ (fG x) (v x) ∂phys := by
      rw [← hmeasure]
      apply integral_restrict_eq_of_zero_outside phys hmeas
      intro x hx
      rw [hvzero x hx, inner_zero_right]
    have hUae : (∫ x : V, inner ℝ (uB x) (Pcover v x) ∂outerPhys) =
        ∫ x : V, inner ℝ (uG x) (Pcover v x) ∂outerPhys :=
      integral_congr_ae (huB.mono fun x hx => congrArg (fun y => inner ℝ y (Pcover v x)) hx)
    have hFae : (∫ x : V, inner ℝ (fB x) (v x) ∂outerPhys) =
        ∫ x : V, inner ℝ (fG x) (v x) ∂outerPhys :=
      integral_congr_ae (hfB.mono fun x hx => congrArg (fun y => inner ℝ y (v x)) hx)
    have hglobalEq := (hglobal v hvsmooth hvcompact (hvsupport.trans hOuter)).2.2
    exact hUae.trans (hUeq.trans (hglobalEq.trans (hFeq.symm.trans hFae.symm)))
  refine ⟨uB, fB, huB, hfB, hubound, hfbound, hlocal, ?_⟩
  intro source hsource0 hsourceD
  obtain ⟨jets, hjets0, hjetsD, hjetsNorm⟩ :=
    hgain uB fB hlocal source hsource0 hsourceD
  refine ⟨jets, hjets0, hjetsD, ?_⟩
  intro m i hm
  exact (hjetsNorm m i hm).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hubound hfbound) le_rfl) hCreg.le)

end KnotHolonomy.ProofExecution20261113.OriginalASDActualRegularWeakSolutionGainsTwoOrdersOnItsSameChart
