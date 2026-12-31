import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDCartanColumnHasItsExactReferenceTraceAndWeightedNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDActualOpenEndsSupplyTheSameGlobalTimeAndProductCylinder
import KnotHolonomy.ProofExecution20261113.OriginalASDActualCartanColumnHasItsAntisymmetricFullAxisGreenFlux
import KnotHolonomy.ProofExecution20261113.OriginalASDMovingCutoffHasItsExactIncomingCartanSlope

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDReferenceGreenFluxIsItsPhysicalIncomingCartanTimeAverage

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1363:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_dcd30ff99f88_B1363_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.Dots.Development.SphereIntegration
open scoped InnerProductSpace

elab "green1363% " key:str : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDScalarGreenExtendsAcrossItsActualAxisAndTimeCutoff"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str key.getString)

elab "timeMetric1363%" : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDEndTimeProfileHasItsExactProductHessian"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "end_vector_pair_with_time")

elab "cutGerm1363%" : term => do
  let root := Lean.Name.num
    ("_private.KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives".toName) 0
  let ns := ((root.str "KnotHolonomy").str "ProofExecution20261113").str
    "OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives"
  Lean.Meta.mkConstWithFreshMVarLevels (ns.str "scalar_mvfderiv_zero_of_germ")

private theorem step_derivative_zero_on_closed_tail (t : ℝ) (ht : 1 ≤ t) :
    deriv Real.smoothTransition t = 0 := by
  have hU : UniqueDiffWithinAt ℝ (Ici (1 : ℝ)) t := uniqueDiffOn_Ici 1 t ht
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    (hs.differentiable (by decide) t).hasDerivAt
  have hc : HasDerivWithinAt Real.smoothTransition 0 (Ici (1 : ℝ)) t :=
    ((hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt).congr_of_mem
      (fun _ hy => Real.smoothTransition.one_of_one_le hy) ht
  exact (hd.hasDerivWithinAt.derivWithin hU).symm.trans (hc.derivWithin hU)

private theorem weighted_coordinates_inner {r : ℕ}
    (d : Fin 4 → ℝ) (a : Fin 4 → EuclideanSpace ℝ (Fin r))
    (x : EuclideanSpace ℝ (Fin r)) :
    inner ℝ
      (WithLp.toLp 2 (fun i : (Fin 1 → Fin 4) × Fin r => a (i.1 0) i.2) :
        EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin r))
      (WithLp.toLp 2 (fun i : (Fin 1 → Fin 4) × Fin r => d (i.1 0) * x i.2)) =
      ∑ i : Fin 4, d i * inner ℝ (a i) x := by
  classical
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  calc
    _ = ∑ j : Fin 1 → Fin 4, d (j 0) * inner ℝ (a (j 0)) x := by
      apply Finset.sum_congr rfl
      intro j _
      rw [PiLp.inner_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change inner ℝ (a (j 0) k) (d (j 0) * x k) =
        d (j 0) * inner ℝ (a (j 0) k) (x k)
      rw [show d (j 0) * x k = d (j 0) • x k from rfl,real_inner_smul_right]
    _ = _ := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 4)) _ _ (fun _ => rfl)

private abbrev TimeTail := ↥(Ioi (1 : ℝ))

private theorem actual_weighted_product_time_average {P B : Type*}
    [MeasurableSpace P] [MeasurableSpace B] (μ : Measure P) (s : Set P)
    (hs : MeasurableSet s) (m : Measure B) [SFinite m]
    (c : B × TimeTail → P) (hc : Measurable c)
    (hmap : Measure.map c (m.prod ((volume : Measure ℝ).comap (Subtype.val : TimeTail → ℝ))) =
      μ.restrict s)
    (r σ : P → ℝ) (hclock : ∀ z : B × TimeTail, r (c z) = z.2.val)
    (ρ slope : ℝ → ℝ) (hSlope : ∀ t : TimeTail, slope t.val = ∫ y : B, σ (c (y,t)) ∂m)
    (hoff : ∀ t ∉ Ioi (1 : ℝ), ρ t = 0)
    (hInt : Integrable (s.indicator (fun p => ρ (r p) * σ p)) μ) :
    Integrable (fun t : ℝ => ρ t * slope t) (volume : Measure ℝ) ∧
      (∫ p, s.indicator (fun p => ρ (r p) * σ p) p ∂μ) = ∫ t : ℝ, ρ t * slope t := by
  classical
  let dt := (volume : Measure ℝ)
  let tm := dt.comap (Subtype.val : TimeTail → ℝ)
  have hmapTime : Measure.map (Subtype.val : TimeTail → ℝ) tm = dt.restrict (Ioi 1) :=
    map_comap_subtype_coe measurableSet_Ioi dt
  let : SigmaFinite tm := SigmaFinite.of_map tm measurable_subtype_coe.aemeasurable
    (by rw [hmapTime]; infer_instance)
  let pWeight (p : P) := ρ (r p) * σ p
  let productWeight (z : B × TimeTail) := ρ z.2.val * σ (c z)
  let timeWeight (t : ℝ) := ρ t * slope t
  have hp : Integrable pWeight (μ.restrict s) := (integrable_indicator_iff hs).mp hInt
  have hmp : MeasurePreserving c (m.prod tm) (μ.restrict s) := ⟨hc,hmap⟩
  have hPoint : pWeight ∘ c = productWeight := by
    funext z
    change ρ (r (c z)) * σ (c z) = _
    rw [hclock z]
  have hProd : Integrable productWeight (m.prod tm) :=
    hPoint ▸ hmp.integrable_comp_of_integrable hp
  have hTime : (fun t : TimeTail => ∫ y : B, productWeight (y,t) ∂m) =
      (fun t : TimeTail => timeWeight t.val) := by
    funext t
    change (∫ y : B, ρ t.val * σ (c (y,t)) ∂m) = ρ t.val * slope t.val
    rw [integral_const_mul,hSlope t]
  have htM : Integrable (fun t : TimeTail => timeWeight t.val) tm :=
    hTime ▸ hProd.integral_prod_right
  let sub : TimeTail → ℝ := Subtype.val
  have he : MeasurableEmbedding sub := MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have htR : Integrable timeWeight (dt.restrict (Ioi 1)) := by
    rw [← hmapTime,he.integrable_map_iff]
    exact htM
  have htZero : ∀ t ∉ Ioi (1 : ℝ), timeWeight t = 0 := by
    intro t ht
    change ρ t * slope t = 0
    rw [hoff t ht,zero_mul]
  obtain ⟨ht,htWhole⟩ :=
    (green1363% "integrable_and_integral_of_zero_outside") dt (Ioi 1)
      measurableSet_Ioi timeWeight htZero htR
  refine ⟨ht,?_⟩
  change (∫ p, s.indicator pWeight p ∂μ) = ∫ t, timeWeight t ∂dt
  calc
    _ = ∫ p, pWeight p ∂(μ.restrict s) := integral_indicator hs
    _ = ∫ z, productWeight z ∂(m.prod tm) := by
      have hma : AEStronglyMeasurable pWeight (Measure.map c (m.prod tm)) := hmap.symm ▸ hp.aestronglyMeasurable
      rw [← hmap,integral_map hc.aemeasurable hma]
      exact congrArg (fun f : B × TimeTail → ℝ => ∫ z, f z ∂(m.prod tm)) hPoint
    _ = ∫ t : TimeTail, timeWeight t.val ∂tm := by
      rw [integral_prod_symm productWeight hProd,hTime]
    _ = ∫ t : ℝ, timeWeight t ∂(dt.restrict (Ioi 1)) := by
      rw [← hmapTime,he.integral_map]
    _ = _ := htWhole.symm

run_cmd recordBoundary "FINITE_PHYSICAL_CONTRACTION_AND_ACTUAL_PRODUCT_TIME_FUBINI_HELPERS"

set_option linter.style.haveILetI false in
theorem the_same_original_reference_cutoff_flux_is_its_signed_incoming_time_average :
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
  let ab := Completion.Ambient disk;
  let cyl := UnitS3 × Completion.PositiveTime;
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  let g := S.metricData.metric;
  let ad := ASDAdjoint.AdjointModel;
  let φstep := Real.smoothTransition;
  let d := fun (u : P → ℝ) (q : P) => mvfderiv (𝓡 4) u q;
  let off := fun e z => endMap e z ∉ Set.range (Completion.surfaceMap disk);
  S.GeometryConditions →
  ∀ (region : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) → Disjoint (region false) (region true) →
      (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e (z : cyl) (hz : off e z), 1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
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
    ∀ cutCyl : ∀ e, Cyl e ≃ₜ (region e : Set P),
      (∀ e (z : Cyl e),
        (((cutCyl e z).val : P).val : Completion.Ambient disk) =
        endMap e (z.1.val, ⟨z.2.val, lt_trans (by norm_num : (0 : ℝ) < 1) z.2.property⟩)) →
      (∀ e (z : Cyl e), r e (cutCyl e z).val = z.2.val) →
      (∀ e, Measure.map (fun z : Cyl e => (cutCyl e z).val) (cylVol e) =
        S.measure.restrict (region e)) →
    ∃ Λ : Bool → ℝ → ab → ℝ,
      (∃ p₀ : UnitS3, ∀ t : Completion.PositiveTime, off false (p₀,t)) ∧
      (∀ e a, 1 < a →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (Λ e a) ∧
        (∀ (z : cyl), Λ e a (endMap e z) = φstep (z.2.val-a)) ∧
        tsupport (Λ e a) ⊆ (endMap e '' {z : cyl | a ≤ z.2.val})) ∧
      let cut := fun e a (q : P) => Λ e a q.val;
      let χ := fun (n : ℕ) (q : P) => 1 - cut false (3+(n : ℝ)) q - cut true (3+(n : ℝ)) q;
      (∀ e a, 1 < a →
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (cut e a) ∧ tsupport (cut e a) ⊆ region e ∧
        (∀ q, 0 ≤ cut e a q ∧ cut e a q ≤ 1) ∧
        (∀ q ∈ region e, r e q ≤ a → cut e a q = 0) ∧
        (∀ q ∈ region e, a+1 ≤ r e q → cut e a q = 1) ∧
        ∀ (z : cyl) (hz : off e z), 1 < z.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel z,
            d (cut e a) (ASDGeometry.endPoint G e z hz) (ASDGeometry.endVector G e z hz v) =
              deriv φstep (z.2.val-a) * v.2) ∧
      (∀ n, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (χ n) ∧
        (∀ q, 0 ≤ χ n q ∧ χ n q ≤ 1) ∧
        (∀ e q, q ∈ region e → r e q ≤ 3+(n : ℝ) → χ n q = 1) ∧
        (∀ e q, q ∈ region e → 4+(n : ℝ) ≤ r e q → χ n q = 0) ∧
        (∀ q, (∀ e, ¬ (q ∈ region e ∧ r e q ∈ Set.Icc (3+(n : ℝ)) (4+(n : ℝ)))) →
          d (χ n) q = 0)) ∧
      (∀ q, ∀ᶠ n in atTop, χ n =ᶠ[𝓝 q] (fun _ => 1)) ∧
      (∃ B > (0 : ℝ), ∀ n q (v : TangentSpace (𝓡 4) q),
        g.tensor q v v = 1 → |d (χ n) q v| ≤ B) ∧
      ∀ ζ : ASDAdjoint.CovariantTensor S.bundle 0,
        ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ad)) ∞
          (fun q => (⟨q,ζ q 0⟩ : TotalSpace ad (ASDAdjoint.Fiber S.bundle))) (region false) →
        (∀ q ∈ region false, ∀ i : Fin 4,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val ζ 1 q
            ![CovariantSobolev.tangentFrame q i] = 0) →
        let cR := fun q : P => cut false 2 q • ζ q;
        CovariantSobolev.SmoothTensor ad cR ∧
        (∀ q ∉ region false, ∀ᶠ x in 𝓝 q, cR x = 0) ∧
        (∀ q ∈ region false, 3 ≤ r false q → cR q = ζ q) ∧
        (∀ q : P, ∀ v : TangentSpace (𝓡 4) q,
          CovariantSobolev.jetAt ad g S.nativeAdjoint.val cR 1 q ![v] =
            d (cut false 2) q v • ζ q 0) ∧
        let μ := S.measure;
        let BundleE := S.bundle;
        let Dref := S.nativeAdjoint;
        let k := ASDDomains.coefficientDimension;
        let β := ASDDomains.coefficientBasis;
        let iso := KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient.originalScalarGradientCoefficientIsometry k;
        let Tensor := ASDAdjoint.CovariantTensor BundleE 0;
        let zero := fun (T : Tensor) => CovariantSobolev.weightedJet ad g Dref.val β
          (fun _ => 1) T (0 : ℕ);
        let grad := fun (T : Tensor) (q : P) =>
          iso (CovariantSobolev.weightedJet ad g Dref.val β (fun _ => 1) T (1 : ℕ) q);
        let dχ := fun (n : ℕ) (i : Fin 4) (q : P) =>
          d (χ n) q (CovariantSobolev.metricFrame g q i);
        let readCut := fun (n : ℕ) (T : Tensor) (q : P) => iso (WithLp.toLp 2
          (fun i : CovariantSobolev.JetIndex (n := 4) (r := k) 0 1 =>
            dχ n (i.1 ⟨0, by decide⟩) q * zero T q ((fun j => Fin.elim0 j),i.2)));
        let ρ := fun (n : ℕ) (t : ℝ) =>
          2 * (1 - φstep (t - (3 + (n : ℝ)))) * deriv φstep (t - (3 + (n : ℝ)));
        ∀ (v : Tensor), CovariantSobolev.SmoothTensor ad v →
        ∀ (σ : P → ℝ),
          (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
            let q := ASDGeometry.endPoint G false z hz;
            let T := ASDGeometry.endVector G false z hz (0, 1);
            σ q = inner ℝ (Dref.val (fun p => v p 0) q T) (ζ q 0)) →
          let fp := fun n q => χ n q * inner ℝ (grad cR q) (readCut n v q);
          let fd := fun n q => χ n q * inner ℝ (grad v q) (readCut n cR q);
          let boundary := fun n q => 2 * (fp n q - fd n q);
          (∀ n q, boundary n q =
            (region false).indicator (fun q => ρ n (r false q) * σ q) q) ∧
          ∀ (slope : ℝ → ℝ),
            (∀ t : Time,
              slope t.val = ∫ y : E false, σ (cutCyl false (y,t)).val ∂(baseVol false)) →
            ∀ n, Integrable (fp n) μ → Integrable (fd n) μ →
            Integrable (fun t : ℝ => ρ n t * slope t) (volume : Measure ℝ) ∧
            2 * ((∫ q : P, fp n q ∂μ) - ∫ q : P, fd n q ∂μ) =
              ∫ t : ℝ, ρ n t * slope t := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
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
  letI : BorelSpace P := ⟨rfl⟩
  intro ab cyl endMap g ad φstep d off hGeom region r hOpen hDisj hRegion hClock
    timeSet Time E Cyl baseVol timeVol cylVol cutCyl _hActualCyl hTimeCyl hMeasure
  obtain ⟨Λ,hP₀,hΛ,hCut,hChi,hPlateau,hUniform,hCartan⟩ :=
    OriginalASDEndTimeCutoffsHaveTheirActualPhysicalDerivatives.both_original_end_time_profiles_supply_the_same_physical_smooth_cutoffs_and_cartan_column
      S hGeom region r hOpen hDisj hRegion hClock
  refine ⟨Λ,hP₀,hΛ,?_⟩
  intro cut χ
  refine ⟨hCut,hChi,hPlateau,hUniform,?_⟩
  intro ζ hζSmooth hζPar cR
  obtain ⟨hCSmooth,_hCGerm,hCValue,hCJet⟩ := hCartan ζ hζSmooth hζPar
  refine ⟨hCSmooth,_hCGerm,hCValue,hCJet,?_⟩
  intro μ BundleE Dref k β iso Tensor zero grad dχ readCut ρ v hv σ hσ fp fd boundary
  run_tac liftM (recordBoundary "SAME_NATIVE_TWO_ENDED_CUTOFF_AND_REFERENCE_CARTAN_COLUMN")
  have hContraction (n : ℕ) (U T : Tensor) (q : P) :
      inner ℝ (grad U q) (readCut n T q) =
        ∑ i : Fin 4, dχ n i q * inner ℝ
          (Dref.val (fun p => U p 0) q (CovariantSobolev.metricFrame g q i)) (T q 0) := by
    let F := CFCMetricReadout.originalFiberIsometry (V := ASDAdjoint.Fiber BundleE) ad q β
    let a (i : Fin 4) := F (Dref.val (fun p => U p 0) q (CovariantSobolev.metricFrame g q i))
    let x := F (T q 0)
    have hA : CovariantSobolev.weightedJet ad g Dref.val β (fun _ => 1) U 1 q =
        (WithLp.toLp 2 (fun i : (Fin 1 → Fin 4) × Fin k => a (i.1 0) i.2) :
          EuclideanSpace ℝ ((Fin 1 → Fin 4) × Fin k)) := by
      apply PiLp.ext
      intro i
      exact ((green1363% "actual_scalar_zero_and_first_jet_coordinates")
        BundleE S.adjoint g Dref.val U q).2 i
    have hZero : zero T q = (WithLp.toLp 2 (fun i : (Fin 0 → Fin 4) × Fin k => x i.2) :
        EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin k)) := by
      exact ((green1363% "actual_scalar_zero_and_first_jet_coordinates")
        BundleE S.adjoint g Dref.val T q).1
    change inner ℝ (iso (CovariantSobolev.weightedJet ad g Dref.val β (fun _ => 1) U 1 q))
      (iso (WithLp.toLp 2 (fun i : (Fin 1 → Fin 4) × Fin k =>
        dχ n (i.1 0) q * zero T q ((fun j => Fin.elim0 j),i.2)))) = _
    rw [iso.inner_map_map,hA,hZero]
    have hp := weighted_coordinates_inner (fun i => dχ n i q) a x
    have hTarget : (∑ i : Fin 4, dχ n i q * inner ℝ (a i) x) =
        ∑ i : Fin 4, dχ n i q * inner ℝ
          (Dref.val (fun p => U p 0) q (CovariantSobolev.metricFrame g q i)) (T q 0) := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun y => dχ n i q * y) (F.inner_map_map _ _)
    exact hp.trans hTarget
  let a (n : ℕ) : ℝ := 3 + (n : ℝ)
  have ha (n : ℕ) : 1 < a n := by
    change (1 : ℝ) < 3+(n:ℝ)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h3a (n : ℕ) : 3 ≤ a n := by
    change (3 : ℝ) ≤ 3+(n:ℝ)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hCutOutside (e : Bool) (u : ℝ) (hu : 1 < u) (q : P) (hq : q ∉ region e) :
      cut e u q = 0 ∧ d (cut e u) q = 0 := by
    have hs : q ∉ tsupport (cut e u) := fun hp => hq ((hCut e u hu).2.1 hp)
    have hG : cut e u =ᶠ[𝓝 q] (0 : P → ℝ) := notMem_tsupport_iff_eventuallyEq.mp hs
    exact ⟨image_eq_zero_of_notMem_tsupport hs,(cutGerm1363%) (cut e u) q hG⟩
  have hRefDer (q : P) (w : TangentSpace (𝓡 4) q) :
      Dref.val (fun p => cR p 0) q w = d (cut false 2) q w • ζ q 0 := by
    have h₁ : (fun _ : Fin 1 => w) = ![w] := by
      funext i
      fin_cases i
      rfl
    have he := original_adjoint_scalar_first_native_jet_value BundleE S.adjoint g Dref.val cR q w
    have ht := congrArg (fun f : Fin 1 → TangentSpace (𝓡 4) q =>
      CovariantSobolev.jetAt ad g Dref.val cR 1 q f) h₁
    exact he.symm.trans (ht.trans (hCJet q w))
  have hChiDer (n : ℕ) (q : P) (w : TangentSpace (𝓡 4) q) :
      d (χ n) q w = -d (cut false (a n)) q w - d (cut true (a n)) q w := by
    have hf := ((hCut false (a n) (ha n)).1 q).mdifferentiableAt (by simp)
    have ht := ((hCut true (a n) (ha n)).1 q).mdifferentiableAt (by simp)
    have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) (fun _ : P => (1 : ℝ)) q :=
      mdifferentiableAt_const
    change mvfderiv (𝓡 4) (((fun _ : P => (1 : ℝ)) - cut false (a n)) - cut true (a n)) q w = _
    rw [mvfderiv_sub (hc.sub hf) ht,mvfderiv_sub hc hf,mvfderiv_const]
    change (0 : ℝ) - d (cut false (a n)) q w - d (cut true (a n)) q w = _
    rw [zero_sub]
  obtain ⟨_hDensityDer,hDensity,_hDensityLim⟩ :=
    OriginalASDMovingCutoffHasItsExactIncomingCartanSlope.the_original_moving_cutoff_flux_has_total_mass_one_and_recovers_the_cartan_slope
  have hρZero (n : ℕ) (t : ℝ) (ht : t ∉ Icc (a n) (a n+1)) : ρ n t = 0 := by
    have hSup : tsupport (ρ n) ⊆ Icc (a n) (a n+1) := (hDensity (a n)).2.2.1
    exact image_eq_zero_of_notMem_tsupport (fun hm => ht (hSup hm))
  have hOffShell (n : ℕ) (p : P)
      (h : ∀ e, ¬ (p ∈ region e ∧ r e p ∈ Icc (a n) (a n+1))) : boundary n p = 0 := by
    rw [show a n + 1 = 4+(n:ℝ) by dsimp [a]; ring] at h
    have hD : d (χ n) p = 0 := (hChi n).2.2.2.2 p h
    simp [boundary,fp,fd,hContraction,dχ,hD]
  run_tac liftM (recordBoundary "SAME_NATIVE_CFC_CONTRACTION_AND_EXACT_BOUNDARY_SUPPORT")
  have hBoundary (n : ℕ) (p : P) : boundary n p =
      (region false).indicator (fun q => ρ n (r false q) * σ q) p := by
    by_cases hp : p ∈ region false
    · rw [Set.indicator_of_mem hp]
      obtain ⟨z,hz,ht,rfl⟩ := (hRegion false p).mp hp
      let q := ASDGeometry.endPoint G false z hz
      have hq : q ∈ region false := hp
      have ho : q ∉ region true := fun h => (Set.disjoint_left.mp hDisj) hq h
      rw [hClock false z hz ht]
      by_cases h3 : 3 ≤ z.2.val
      · obtain ⟨L,hL⟩ :=
          original_actual_endVector_is_continuous_linear_equivalence G false z hz
        have hpull (w : TangentSpace (𝓡 4) q) :
            ASDGeometry.endVector G false z hz (L.symm w) = w :=
          (hL _).symm.trans (L.apply_symm_apply w)
        have hCutDer (u : ℝ) (hu : 1 < u) (w : TangentSpace (𝓡 4) q) :
            d (cut false u) q w = deriv φstep (z.2.val-u) * (L.symm w).2 := by
          have h := (hCut false u hu).2.2.2.2.2 z hz ht (L.symm w)
          rw [hpull w] at h
          exact h
        have hRefZero (w : TangentSpace (𝓡 4) q) :
            Dref.val (fun p => cR p 0) q w = 0 := by
          rw [hRefDer,hCutDer 2 (by norm_num),step_derivative_zero_on_closed_tail _ (by linarith),zero_mul,zero_smul]
        have hCeq : cR q = ζ q := hCValue q hq (by
          change 3 ≤ r false (ASDGeometry.endPoint G false z hz)
          rw [hClock false z hz ht]
          exact h3)
        let m := CovariantSobolev.metricFrame g q
        let θ (i : Fin 4) := (L.symm (m i)).2
        let T : TangentSpace (𝓡 4) q := ASDGeometry.endVector G false z hz (0,1)
        let ONB := CFCMetricReadout.originalMetricONB g q
        let N := PhysicalTangentMetric.PhysicalTangent.toNative g q
        let t := N.symm T
        have hONB (i : Fin 4) : ONB i = N.symm (m i) :=
          congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i
        have hθ (i : Fin 4) : θ i = inner ℝ (ONB i) t := by
          rw [hONB]
          change θ i = g.tensor q (N (N.symm (m i))) (N t)
          rw [N.apply_symm_apply,show N t = T from N.apply_symm_apply _]
          have h := (timeMetric1363%) G S.metricData ν hGeom.metric false z ht hz (L.symm (m i))
          rw [hpull (m i)] at h
          exact h.symm
        have hTimeBasis : (∑ i : Fin 4, θ i • m i) = T := by
          apply N.symm.injective
          rw [map_sum]
          simp only [map_smul,← hONB,hθ]
          exact ONB.sum_repr' t
        have hTimeSum : (∑ i : Fin 4, θ i * inner ℝ
            (Dref.val (fun p => v p 0) q (m i)) (ζ q 0)) = σ q := by
          have h := congrArg (fun w => inner ℝ (Dref.val (fun p => v p 0) q w) (ζ q 0)) hTimeBasis
          simp only [map_sum,map_smul,sum_inner,real_inner_smul_left] at h
          exact h.trans (hσ z hz ht).symm
        have hFrameDer (i : Fin 4) :
            dχ n i q = -(deriv φstep (z.2.val-a n)) * θ i := by
          change d (χ n) q (m i) = _
          rw [hChiDer,hCutDer (a n) (ha n),(hCutOutside true (a n) (ha n) q ho).2]
          change -(deriv φstep (z.2.val - a n) * θ i) - 0 = _
          ring
        have hχVal : χ n q = 1 - φstep (z.2.val-a n) := by
          change 1 - cut false (a n) q - cut true (a n) q = _
          have hs : cut false (a n) q = φstep (z.2.val-a n) :=
            (hΛ false (a n) (ha n)).2.1 z
          rw [hs,(hCutOutside true (a n) (ha n) q ho).1,sub_zero]
        have hfpZero : fp n q = 0 := by
          change χ n q * inner ℝ (grad cR q) (readCut n v q) = 0
          rw [hContraction,mul_eq_zero]
          right
          apply Finset.sum_eq_zero
          intro i _
          rw [hRefZero,inner_zero_left,mul_zero]
        have hfdSum : inner ℝ (grad v q) (readCut n cR q) =
            -(deriv φstep (z.2.val-a n)) * σ q := by
          rw [hContraction,← hTimeSum,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hFrameDer i,hCeq]
          change _ = -(deriv φstep (z.2.val - a n)) *
            (θ i * inner ℝ (Dref.val (fun p => v p 0) q (m i)) (ζ q 0))
          ring
        have hfdVal : fd n q = χ n q * (-(deriv φstep (z.2.val-a n)) * σ q) :=
          congrArg (fun x => χ n q * x) hfdSum
        change 2 * (fp n q - fd n q) = ρ n z.2.val * σ q
        rw [hfpZero,hfdVal,hχVal]
        dsimp only [ρ,a]
        ring
      · have hn : z.2.val ∉ Icc (a n) (a n+1) := fun h => h3 ((h3a n).trans h.1)
        have hL : ∀ e, ¬ (q ∈ region e ∧ r e q ∈ Icc (a n) (a n+1)) := by
          intro e h
          cases e
          · apply hn
            simpa only [q,hClock false z hz ht] using h.2
          · exact ho h.1
        change boundary n q = _
        rw [hOffShell n q hL,hρZero n _ hn,zero_mul]
    · rw [Set.indicator_of_notMem hp]
      have hC0 : cR p = 0 := (_hCGerm p hp).self_of_nhds
      have hD0 (w : TangentSpace (𝓡 4) p) : Dref.val (fun q => cR q 0) p w = 0 := by
        rw [hRefDer,(hCutOutside false 2 (by norm_num) p hp).2]
        simp
      have hfp0 : fp n p = 0 := by
        change χ n p * inner ℝ (grad cR p) (readCut n v p) = 0
        rw [hContraction,mul_eq_zero]
        right
        apply Finset.sum_eq_zero
        intro i _
        rw [hD0,inner_zero_left,mul_zero]
      have hfd0 : fd n p = 0 := by
        change χ n p * inner ℝ (grad v p) (readCut n cR p) = 0
        rw [hContraction,mul_eq_zero]
        right
        apply Finset.sum_eq_zero
        intro i _
        rw [hC0,zero_apply,inner_zero_right,mul_zero]
      change 2 * (fp n p - fd n p) = 0
      rw [hfp0,hfd0,sub_zero,mul_zero]
  refine ⟨hBoundary,?_⟩
  run_tac liftM (recordBoundary "INCOMING_UNIT_TIME_VECTOR_GIVES_THE_POSITIVE_SIGNED_DENSITY")
  intro slope hSlope n hfp hfd
  have hInt : Integrable (boundary n) μ := (hfp.sub hfd).const_mul 2
  have hEq : boundary n = (region false).indicator (fun q => ρ n (r false q) * σ q) :=
    funext (hBoundary n)
  have hInt' : Integrable ((region false).indicator (fun q => ρ n (r false q) * σ q)) μ := hEq ▸ hInt
  letI : IsFiniteMeasure (baseVol false) :=
    patchedConeMeasure_isFinite (ASDGeometry.endKnot (K := K) false) (by exact_mod_cast hGeom.metric.1)
  let C : E false × Time → P := fun z => (cutCyl false z).val
  have hMeas : Measurable C := (continuous_subtype_val.comp (cutCyl false).continuous).measurable
  have hρOff (t : ℝ) (ht : t ∉ Ioi (1 : ℝ)) : ρ n t = 0 := by
    refine hρZero n t (fun h => ht ?_)
    exact (ha n).trans_le h.1
  obtain ⟨htInt,hAvg⟩ := actual_weighted_product_time_average μ (region false) (hOpen false).measurableSet
    (baseVol false) C hMeas (hMeasure false) (r false) σ (hTimeCyl false) (ρ n) slope hSlope hρOff hInt'
  refine ⟨htInt,?_⟩
  calc
    _ = ∫ p : P, boundary n p ∂μ := by
      change 2 * ((∫ p : P, fp n p ∂μ) - ∫ p : P, fd n p ∂μ) =
        ∫ p : P, 2 * (fp n p - fd n p) ∂μ
      rw [integral_const_mul,integral_sub hfp hfd]
    _ = _ := by
      rw [hEq]
      exact hAvg

run_cmd recordBoundary "SAME_ACTUAL_PRODUCT_MEASURE_GIVES_THE_INCOMING_CARTAN_TIME_AVERAGE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDReferenceGreenFluxIsItsPhysicalIncomingCartanTimeAverage
