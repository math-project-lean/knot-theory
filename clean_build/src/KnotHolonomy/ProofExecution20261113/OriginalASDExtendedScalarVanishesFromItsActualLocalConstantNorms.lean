import KnotHolonomy.ProofExecution20261113.OriginalASDMetricVolumeHasFullSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarConstantNormVanishesOnItsActualExtendedDomain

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarVanishesFromItsActualLocalConstantNorms

universe u v

private def recordBoundary (name : String) : Lean.Elab.Command.CommandElabM Unit := do
  let out ← IO.getStdout
  out.putStrLn ("B1091_BOUNDARY " ++ name)
  out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.style.haveILetI false in
private theorem ae_constant_of_locally_ae_constant
    {P : Type*} [TopologicalSpace P] [SecondCountableTopology P] [PreconnectedSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P]
    (μ : Measure P) [Measure.IsOpenPosMeasure μ] (f : P → ℝ)
    (hLocal : ∀ p : P, ∃ (U : Set P) (a : ℝ), IsOpen U ∧ p ∈ U ∧
      ∀ᵐ q ∂(μ.restrict U), f q = a) :
    ∃ a : ℝ, ∀ᵐ q ∂μ, f q = a := by
  classical
  choose U a hU using hLocal
  have hOpen (p : P) : IsOpen (U p) := (hU p).1
  have hMem (p : P) : p ∈ U p := (hU p).2.1
  have hAe (p : P) : ∀ᵐ q ∂(μ.restrict (U p)), f q = a p := (hU p).2.2
  have hAgree (p q : P) (hq : q ∈ U p) : a q = a p := by
    have hNonzero : μ (U p ∩ U q) ≠ 0 :=
      ((hOpen p).inter (hOpen q)).measure_ne_zero μ ⟨q, hq, hMem q⟩
    letI : (ae (μ.restrict (U p ∩ U q))).NeBot :=
      ae_neBot.mpr (mt Measure.restrict_eq_zero.mp hNonzero)
    have hpOnOverlap := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_left : U p ∩ U q ⊆ U p) (hAe p)
    have hqOnOverlap := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_right : U p ∩ U q ⊆ U q) (hAe q)
    obtain ⟨y, hyP, hyQ⟩ := (hpOnOverlap.and hqOnOverlap).exists
    exact hyQ.symm.trans hyP
  have hLC : IsLocallyConstant a :=
    (IsLocallyConstant.iff_exists_open a).mpr fun p => ⟨U p, hOpen p, hMem p, hAgree p⟩
  by_cases hNonempty : Nonempty P
  · obtain ⟨p₀⟩ := hNonempty
    have hConst (p : P) : a p = a p₀ := congrFun (hLC.eq_const p₀) p
    have hCover : (univ : Set P) ⊆ ⋃ p, U p :=
      fun p _ => mem_iUnion.mpr ⟨p, hMem p⟩
    obtain ⟨s, hs, hSubcover⟩ := isLindelof_univ.elim_countable_subcover U hOpen hCover
    letI : Countable s := hs.to_subtype
    have hEach : ∀ (p : s), ∀ᵐ q ∂μ, q ∈ U p.val → f q = a p₀ := fun p =>
      (ae_restrict_iff' (hOpen p.val).measurableSet).mp
        ((hAe p.val).mono fun _ h => h.trans (hConst p.val))
    refine ⟨a p₀, ?_⟩
    filter_upwards [ae_all_iff.mpr hEach] with q hq
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp (hSubcover (mem_univ q))
    exact hq ⟨p, hp⟩ hqp
  · exact ⟨0, Eventually.of_forall fun q => (hNonempty ⟨q⟩).elim⟩

run_cmd recordBoundary "POSITIVE_OVERLAP_AND_COUNTABLE_GLUING"

set_option linter.style.haveILetI false in
set_option linter.unusedVariables false in
theorem same_original_locally_constant_ae_fiber_norm_forces_both_coordinates_to_vanish :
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
  let baseVol := fun e : Bool =>
    KnotHolonomy.Dots.Development.SphereIntegration.patchedConeMeasure
      (ASDGeometry.endKnot (K := K) e) (ν : ℝ);
  let endMap := fun e : Bool => ASDGeometry.openEndMap (d := disk) e;
  PreconnectedSpace P → S.GeometryConditions → S.EndWeightConditions (fun e : Bool => e = false) →
  ∀ (region : Bool → Set P) (readTime : Bool → P → ℝ),
      (∀ e, IsOpen (region e)) →
      (∀ e q, q ∈ region e ↔ ∃ (z : UnitS3 × Completion.PositiveTime)
        (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
      (∀ e z (hz : endMap e z ∉ Set.range (Completion.surfaceMap disk)), 1 < z.2.val →
        readTime e (ASDGeometry.endPoint G e z hz) = z.2.val) →
      (∀ e, Measurable (readTime e)) →
      Disjoint (region false) (region true) →
      ∀ (k : ℕ),
      let W := ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference.val.val S.nativeAdjoint 0 k;
      let Tensor₀ := ASDAdjoint.CovariantTensor S.bundle 0;
      ∀ (ζ : Tensor₀) (χR : P → ℝ),
        (∀ q ∈ region false, ‖ζ q 0‖ = 1) →
        (∀ q ∉ region false, χR q = 0) →
        (∀ q ∈ region false, 3 ≤ readTime false q → χR q = 1) →
      ∀ (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
        (enc : X ≃ₜ W) (read : X → Tensor₀),
        (∀ x, ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric
          S.measure S.reference.val.val S.nativeAdjoint 0 k S.weight (enc x) (read x)) →
        (∀ x y (c : ℝ), read (x + c • y) = read x + c • read y) →
      let cR : Tensor₀ := fun q => χR q • ζ q;
      let D := WithLp 2 (X × ℝ);
      let readD : D → Tensor₀ := fun x => read (WithLp.ofLp x).1 + (WithLp.ofLp x).2 • cR;
      ∀ (x : D),
        (∀ p : P, ∃ (U : Set P) (a : ℝ), IsOpen U ∧ p ∈ U ∧
          ∀ᵐ q ∂(S.measure.restrict U), ‖readD x q 0‖ = a) →
        (∀ᵐ q ∂S.measure, ‖readD x q 0‖ = 0) ∧
        (WithLp.ofLp x).1 = 0 ∧ (WithLp.ofLp x).2 = 0 ∧
        (∀ᵐ q ∂S.measure, readD x q 0 = 0)
:= by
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
  intro baseVol endMap hConn hGeom hWeight region readTime hOpen hRegion hTime hMeas hDisjoint
    k W Tensor₀ ζ χR hNorm hCutoff hPlateau X instX instXR enc read hReal hLinear
    cR D readD x hLocal
  letI : PreconnectedSpace P := hConn
  letI : SecondCountableTopology P := ASDGeometry.complementSecondCountable G
  letI : BorelSpace P := ⟨rfl⟩
  letI : Measure.IsOpenPosMeasure S.measure :=
    OriginalASDMetricVolumeHasFullSupport.the_same_original_metric_volume_is_positive_on_every_nonempty_open_set
      G S.metricData.metric S.measure hGeom.volume
  obtain ⟨a, hAe⟩ := ae_constant_of_locally_ae_constant S.measure
    (fun q : P => ‖readD x q 0‖) hLocal
  obtain ⟨ha, hSobolev, hCartan, hRead⟩ :=
    OriginalASDScalarConstantNormVanishesOnItsActualExtendedDomain.same_extended_original_scalar_with_constant_ae_fiber_norm_is_zero
      S hGeom hWeight region readTime hOpen hRegion hTime hMeas hDisjoint k ζ χR
        hNorm hCutoff hPlateau X enc read hReal hLinear x a hAe
  exact ⟨hAe.mono (fun _ hq => hq.trans ha), hSobolev, hCartan, hRead⟩

run_cmd recordBoundary "ACTUAL_NORM_AND_BOTH_COORDINATES_VANISH"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDExtendedScalarVanishesFromItsActualLocalConstantNorms
