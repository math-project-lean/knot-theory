import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHarmonicColorsHaveTheirActualNativeTimeDerivative
import KnotHolonomy.ProofExecution20261113.OriginalASDIncomingEndHasItsLiteralUnitParallelCartanSection
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarEndL2HasItsLiteralBoundaryColors
import KnotHolonomy.ProofExecution20261113.OriginalASDEndMetricVolumeIsTheLiteralCylinderProduct
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceGreenFluxIsItsPhysicalIncomingCartanTimeAverage

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndColorPreservesActualCartanFluxAndSpeed

universe u

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1389:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_093c610ba655_B1389_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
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
  letI := G.ambientT2;
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk);
  let C := SU2HilbertTrace.HilbertSU2;
  let idColor := AdjointModelIdentification.modelIdentification.val;
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let Kb := fun e : Bool => ASDGeometry.endKnot (K := K) e;
  let B := fun e : Bool => KnotHolonomy.Family.KnotComplement.Complement (Kb e);
  let μb := fun e : Bool => patchedConeMeasure (Kb e) (ν : ℝ);
  let I := Set.Ioi (1 : ℝ);
  let Time := ↥I;
  let pos := fun (t : Time) =>
    (⟨t.val, lt_trans (by norm_num : (0 : ℝ) < 1) t.property⟩ : Completion.PositiveTime);
  let read := fun (e : Bool) (q : P) (a : ASDAdjoint.Fiber E q) => (idColor
    (OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient E e q a) : C);
  ∀ (region : Bool → Set P),
    (∀ e q, q ∈ region e ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (cylRead : ∀ e, (B e × Time) ≃ₜ (region e : Set P))
    (hCyl : ∀ e (p : B e × Time),
      (((cylRead e p).val : P).val : Completion.Ambient disk) =
        ASDGeometry.openEndMap (d := disk) e (p.1.val, pos p.2)),
    let hOff := fun (e : Bool) (y : B e) (t : Time) =>
      show off e (y.val,pos t) from by
        change ASDGeometry.openEndMap (d := disk) e (y.val,pos t) ∉ Set.range (Completion.surfaceMap disk)
        rw [← hCyl e (y,t)]
        exact (cylRead e (y,t)).val.property;
    let p := fun (e : Bool) (y : B e) (t : Time) =>
      ASDGeometry.endPoint G e (y.val,pos t) (hOff e y t);
    let τ := fun (e : Bool) (y : B e) (t : Time) =>
      ASDGeometry.endVector G e (y.val,pos t) (hOff e y t) (0,1);
    let color := FixedCone.referenceColor;
    ∀ (v ζ : Tensor),
      (∀ q ∈ region false, OriginalASDDataToCoulombQuotient.originalActualAdjointEndCoefficient
        E false q (ζ q 0) = idColor.symm color) →
    let F := fun (e : Bool) (z : B e × ℝ) =>
      if ht : z.2 ∈ I then
        let q := p e z.1 ⟨z.2,ht⟩;
        read e q (v q 0)
      else 0;
    let dF := fun (e : Bool) (z : B e × ℝ) =>
      if ht : z.2 ∈ I then
        let q := p e z.1 ⟨z.2,ht⟩;
        read e q (Dref.val (fun x => v x 0) q (τ e z.1 ⟨z.2,ht⟩))
      else 0;
    (∀ e (y : B e) (t : Time),
      ‖dF e (y,t.val)‖ = ‖Dref.val (fun x => v x 0) (p e y t) (τ e y t)‖ ∧
      ∀ c : ℝ, let ce := if e then (0 : ℝ) else c;
        ‖F e (y,t.val) - ce • color‖ =
          ‖v (p e y t) 0 - ce • ζ (p e y t) 0‖) ∧
    ∃ σ : P → ℝ,
      (∀ q ∉ region false, σ q = 0) ∧
      (∀ (z : cyl) (hz : off false z), 1 < z.2.val →
        let q := ASDGeometry.endPoint G false z hz;
        let T := ASDGeometry.endVector G false z hz (0,1);
        σ q = inner ℝ (Dref.val (fun q => v q 0) q T) (ζ q 0)) ∧
      (∀ (y : B false) (t : Time),
        σ (cylRead false (y,t)).val = inner ℝ (dF false (y,t.val)) color) ∧
      ∀ t : Time,
        (∫ y : B false, σ (cylRead false (y,t)).val ∂(μb false)) =
          ∫ y : B false, inner ℝ (dF false (y,t.val)) color ∂(μb false)


run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_native_end_time_derivative_has_its_actual_color_norm_and_cartan_pairing : literalOriginalJudgment.{u} := by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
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
  letI := G.ambientT2
  intro E J g Aref Dref cyl off C idColor Tensor Kb B μb I Time pos read
    region hRegion cylRead hCyl hOff p τ color v ζ hζ F dF
  have hPoint (e : Bool) (y : B e) (t : Time) :
      p e y t = (cylRead e (y,t)).val := Subtype.ext (hCyl e (y,t)).symm
  have hIso (e : Bool) (z : cyl) (hz : off e z) :
      ∃ U : ASDAdjoint.Fiber E (ASDGeometry.endPoint G e z hz) ≃ₗᵢ[ℝ] C,
        ∀ a, read e (ASDGeometry.endPoint G e z hz) a = U a := by
    obtain ⟨U,hU⟩ := original_actual_adjoint_end_coefficient_is_same_unitary_value E e z hz
    exact ⟨U.trans idColor,fun a => congrArg idColor (hU a)⟩
  have hReadZeta (q : P) (hq : q ∈ region false) : read false q (ζ q 0) = color := by
    change idColor (originalActualAdjointEndCoefficient E false q (ζ q 0)) = color
    rw [hζ q hq,idColor.apply_symm_apply]
  have hF (e : Bool) (y : B e) (t : Time) :
      F e (y,t.val) = read e (p e y t) (v (p e y t) 0) := by
    obtain ⟨t,ht⟩ := t
    exact dite_eq_left ht
  have hD (e : Bool) (y : B e) (t : Time) :
      dF e (y,t.val) = read e (p e y t)
        (Dref.val (fun q => v q 0) (p e y t) (τ e y t)) := by
    obtain ⟨t,ht⟩ := t
    exact dite_eq_left ht
  refine ⟨?_,?_⟩
  · intro e y t
    obtain ⟨U,hU⟩ := hIso e (y.val,pos t) (hOff e y t)
    have hVal (a : ASDAdjoint.Fiber E (p e y t)) : read e (p e y t) a = U a := hU a
    refine ⟨?_,?_⟩
    · rw [hD,hVal,U.norm_map]
    · intro c ce
      cases e
      · change ‖F false (y,t.val) - c • color‖ = ‖v (p false y t) 0 - c • ζ (p false y t) 0‖
        have hp : p false y t ∈ region false := (hPoint false y t).symm ▸ (cylRead false (y,t)).property
        have hColor : U (ζ (p false y t) 0) = color :=
          (hVal _).symm.trans (hReadZeta _ hp)
        rw [hF,hVal,← hColor,← map_smul,← map_sub,U.norm_map]
      · change ‖F true (y,t.val) - (0 : ℝ) • color‖ =
          ‖v (p true y t) 0 - (0 : ℝ) • ζ (p true y t) 0‖
        simp only [zero_smul,sub_zero,hF,hVal,U.norm_map]
  run_tac liftM (recordBoundary "ACTUAL_COLOR_ISOMETRY_GIVES_BOTH_POINTWISE_NORM_FORMULAS")

  let σ : P → ℝ := fun q =>
    if hq : q ∈ region false then
      let a := (cylRead false).symm ⟨q,hq⟩
      inner ℝ (dF false (a.1,a.2.val)) color
    else 0
  have hSigmaChart (y : B false) (t : Time) :
      σ (cylRead false (y,t)).val = inner ℝ (dF false (y,t.val)) color := by
    let a := (cylRead false).symm (cylRead false (y,t))
    have h : σ (cylRead false (y,t)).val = inner ℝ (dF false (a.1,a.2.val)) color :=
      dite_eq_left (cylRead false (y,t)).property
    simpa only [a,Homeomorph.symm_apply_apply] using h
  have hEndInj : Injective (ASDGeometry.openEndMap (d := disk) false) :=
    G.innerOpenEnd_openEmbedding.injective
  let slope (z : cyl) (hz : off false z) : C :=
    let q := ASDGeometry.endPoint G false z hz
    read false q (Dref.val (fun x => v x 0) q (ASDGeometry.endVector G false z hz (0,1)))
  have hSlopeCongr (a z : cyl) (ha : off false a) (hz : off false z) (he : a = z) :
      slope a ha = slope z hz := by
    subst z
    rfl
  refine ⟨σ,?_,?_,hSigmaChart,?_⟩
  · intro q hq
    exact dite_eq_right hq
  · intro z hz ht q T
    have hq : q ∈ region false := (hRegion false q).mpr ⟨z,hz,ht,rfl⟩
    let a := (cylRead false).symm ⟨q,hq⟩
    have ha : cylRead false a = ⟨q,hq⟩ := (cylRead false).apply_symm_apply _
    have hInput : (a.1.val,pos a.2) = z := by
      apply hEndInj
      exact (hCyl false a).symm.trans (congrArg (fun x : region false => x.val.val) ha)
    have hSigma : σ q = inner ℝ (dF false (a.1,a.2.val)) color := dite_eq_left hq
    have hProfile : dF false (a.1,a.2.val) = slope z hz :=
      (hD false a.1 a.2).trans (hSlopeCongr _ z (hOff false a.1 a.2) hz hInput)
    obtain ⟨U,hU⟩ := hIso false z hz
    have hVal (c : ASDAdjoint.Fiber E q) : read false q c = U c := hU c
    calc
      _ = inner ℝ (dF false (a.1,a.2.val)) color := hSigma
      _ = inner ℝ (slope z hz) color := congrArg (fun w => inner ℝ w color) hProfile
      _ = inner ℝ (U (Dref.val (fun x => v x 0) q T)) (U (ζ q 0)) := by
        change inner ℝ (read false q (Dref.val (fun x => v x 0) q T)) color = _
        rw [← hReadZeta q hq,hVal,hVal]
      _ = _ := U.inner_map_map _ _
  · intro t
    exact integral_congr_ae (Eventually.of_forall fun y => hSigmaChart y t)


run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_native_end_time_derivative_has_its_actual_color_norm_and_cartan_pairing

end KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndColorPreservesActualCartanFluxAndSpeed
