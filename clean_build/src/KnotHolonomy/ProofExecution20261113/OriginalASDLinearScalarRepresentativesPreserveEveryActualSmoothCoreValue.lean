import KnotHolonomy.ProofExecution20261113.OriginalASDLinearRankZeroPhysicalRepresentativesFeedItsSameEndGraph
import KnotHolonomy.ProofExecution20261113.OriginalASDMetricVolumeHasFullSupport
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 24000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDLinearScalarRepresentativesPreserveEveryActualSmoothCoreValue

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1349:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_384d701f9fab_B1349_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem extend_smooth_read_choice
    {P H T Z : Type*} [MeasurableSpace P] (μ : Measure P)
    [AddCommGroup H] [Module ℝ H] [AddCommGroup T] [Module ℝ T]
    [AddCommGroup Z] [Module ℝ Z]
    (Read : T →ₗ[ℝ] (P → Z)) (smooth : Submodule ℝ T)
    (unique : ∀ s t : T, s ∈ smooth → t ∈ smooth → Read s =ᵐ[μ] Read t → s = t)
    (old : H →ₗ[ℝ] T) :
    ∃ L : H →ₗ[ℝ] T,
      (∀ f : H, Read (L f) =ᵐ[μ] Read (old f)) ∧
      ∀ (f : H) (t : T), t ∈ smooth → Read t =ᵐ[μ] Read (old f) → L f = t := by
  let good : Submodule ℝ H :=
    { carrier := {f | ∃ t ∈ smooth, Read t =ᵐ[μ] Read (old f)}
      zero_mem' := ⟨0,smooth.zero_mem,by simp⟩
      add_mem' := by
        rintro f g ⟨s,hs,hf⟩ ⟨t,ht,hg⟩
        refine ⟨s+t,smooth.add_mem hs ht,?_⟩
        change Read (s+t) =ᵐ[μ] Read (old (f+g))
        simp only [map_add]
        exact hf.add hg
      smul_mem' := by
        rintro a f ⟨t,ht,hf⟩
        refine ⟨a • t,smooth.smul_mem a ht,?_⟩
        change Read (a • t) =ᵐ[μ] Read (old (a • f))
        simp only [map_smul]
        exact hf.const_smul a }
  let pick (f : good) : T := f.property.choose
  have hpick (f : good) : pick f ∈ smooth ∧ Read (pick f) =ᵐ[μ] Read (old f.val) :=
    f.property.choose_spec
  let selected : good →ₗ[ℝ] T :=
    { toFun := pick
      map_add' := by
        intro f g
        apply unique _ _ (hpick _).1 (smooth.add_mem (hpick f).1 (hpick g).1)
        refine (hpick (f+g)).2.trans ?_
        simpa only [Submodule.coe_add,map_add] using ((hpick f).2.add (hpick g).2).symm
      map_smul' := by
        intro r f
        apply unique _ _ (hpick _).1 (smooth.smul_mem r (hpick f).1)
        refine (hpick (r • f)).2.trans ?_
        simpa only [Submodule.coe_smul,map_smul,RingHom.id_apply] using ((hpick f).2.const_smul r).symm }
  let negligible : Submodule ℝ T :=
    { carrier := {t | Read t =ᵐ[μ] 0}
      zero_mem' := by simp
      add_mem' := by
        intro s t hs ht
        change Read s =ᵐ[μ] 0 at hs
        change Read t =ᵐ[μ] 0 at ht
        change Read (s+t) =ᵐ[μ] 0
        simpa only [map_add,zero_add] using hs.add ht
      smul_mem' := by
        intro r t ht
        change Read t =ᵐ[μ] 0 at ht
        change Read (r • t) =ᵐ[μ] 0
        simpa only [map_smul,smul_zero] using ht.const_smul r }
  let difference : good →ₗ[ℝ] T := selected - old.comp good.subtype
  have hdifference (f : good) : difference f ∈ negligible := by
    change Read (pick f - old f.val) =ᵐ[μ] 0
    rw [map_sub]
    filter_upwards [(hpick f).2] with x hx
    change Read (pick f) x = Read (old f.val) x at hx
    change Read (pick f) x - Read (old f.val) x = 0
    rw [hx,sub_self]
  let adjust := difference.codRestrict negligible hdifference
  obtain ⟨extend,hextend⟩ := adjust.exists_extend
  let L := old + negligible.subtype.comp extend
  refine ⟨L,?_,?_⟩
  · intro f
    have hz : Read (extend f).val =ᵐ[μ] 0 := (extend f).property
    change Read (old f + (extend f).val) =ᵐ[μ] Read (old f)
    rw [map_add]
    filter_upwards [hz] with x hx
    change Read (extend f).val x = 0 at hx
    change Read (old f) x + Read (extend f).val x = Read (old f) x
    rw [hx,add_zero]
  · intro f t ht hr
    let fg : good := ⟨f,t,ht,hr⟩
    have he : extend f = adjust fg := DFunLike.congr_fun hextend fg
    have hp : pick fg = t := unique _ _ (hpick fg).1 ht ((hpick fg).2.trans hr.symm)
    change old f + (extend f).val = t
    rw [he]
    change old f + (pick fg - old f) = t
    rw [add_comm,sub_add_cancel,hp]

run_cmd recordBoundary "LINEAR_CORRECTION_FROM_SMOOTH_CLASSES"

set_option linter.style.haveILetI false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.unusedVariables false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_linear_scalar_representative_is_pointwise_exact_on_original_smooth_values :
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
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let b := ASDDomains.coefficientBasis;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  let Z := CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 0 0;
  let H := Lp Z 2 μ;
  let Tensor := ASDAdjoint.CovariantTensor E 0;
  let read := fun (a : Tensor) (p : P) =>
    CovariantWeakSobolev.weightedTensor ad g b (fun _ => 1) a p;
  let Sob := fun k : ℕ => ASDDomains.Sobolev E J S.atlas g μ Aref Dref 0 k;
  let z0 := fun (k : ℕ) (a : Sob k) =>
    ASDDomains.zeroJet E J S.atlas g μ Aref Dref 0 k a;
  S.GeometryConditions →
  KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S
    (fun e : Bool => e = false) →
  ∃ (Rep : H →ₗ[ℝ] (P → Z)) (Phys : H → Tensor),
    (∀ f : H, MemLp (Rep f) 2 μ ∧ (Rep f : P → Z) =ᵐ[μ] fun p => f p) ∧
    (∀ (f h : H) (r : ℝ), Phys (f + r • h) = Phys f + r • Phys h) ∧
    (∀ f : H, ∀ p : P, read (Phys f) p = S.weight p • Rep f p) ∧
    (∀ (k : ℕ) (a : Sob k),
      ASDDomains.PhysicalRealization E J S.atlas g μ Aref Dref 0 k S.weight a (Phys (z0 k a))) ∧
    (∀ (f : H) (T : Tensor), CovariantSobolev.SmoothTensor ad T →
      ((fun p : P => read T p) =ᵐ[μ] fun p => S.weight p • f p) → Phys f = T) ∧
    ∀ (k : ℕ) (a : ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 k),
      Phys (z0 k (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 k a)) =
        (fun p : P => S.weight p • a.val.val p)

:= by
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
  letI : BorelSpace P := ⟨rfl⟩
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  intro E J g Aref Dref b ad μ Z H Tensor read Sob z0 hGeom hWeight
  letI : Measure.IsOpenPosMeasure (μ : Measure P) :=
    OriginalASDMetricVolumeHasFullSupport.the_same_original_metric_volume_is_positive_on_every_nonempty_open_set
      G g μ hGeom.volume
  obtain ⟨_,hWeightSmooth,hWeightPos,_⟩ :=
    OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift.the_original_regular_weight_has_the_same_positive_full_axis_lift_and_signed_end_jets
      S hGeom (fun e : Bool => e = false) hWeight
  obtain ⟨Rep0,Phys0,hRep0,hPhys0,hPoint0,_⟩ :=
    OriginalASDLinearRankZeroPhysicalRepresentativesFeedItsSameEndGraph.the_actual_weighted_scalar_completions_have_one_linear_physical_representative_choice
      S
  have hPhys00 : Phys0 0 = 0 := by
    have h : Phys0 0 = Phys0 0 + Phys0 0 := by simpa using hPhys0 0 0 1
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  let old : H →ₗ[ℝ] Tensor :=
    { toFun := Phys0
      map_add' := fun f h => by simpa using hPhys0 f h 1
      map_smul' := fun r f => by simpa [hPhys00] using hPhys0 0 f r }
  run_tac liftM (recordBoundary "ACTUAL_LINEAR_PARENT_AND_FULL_SUPPORT")
  let Adj := ASDAdjoint.Fiber E
  let nCoeff := ASDDomains.coefficientDimension
  let Coeff := EuclideanSpace ℝ (Fin nCoeff)
  let enc (x : P) : Adj x →ₗᵢ[ℝ] Coeff :=
    CFCMetricReadout.originalFiberIsometry (V := Adj) ad x b
  have hReadAt (A : Tensor) (x : P) (a : (Fin 0 → Fin 4) × Fin nCoeff) :
      read A x a = enc x (A x 0) a.2 := by
    change (1 : ℝ) * CovariantSobolev.metricFiberCoefficient ad b x
      (A x (fun j => CovariantSobolev.metricFrame g x (a.1 j))) a.2 = _
    have hEmpty : (fun j : Fin 0 => CovariantSobolev.metricFrame g x (a.1 j)) = 0 :=
      Subsingleton.elim _ _
    rw [one_mul,hEmpty]
    exact (congrArg (fun s : Coeff => s a.2)
      (congrFun (CFCMetricReadout.originalFiberIsometry_full_value (n := 4) (V := Adj) ad x b)
        (A x 0))).symm
  let scale (r : P → ℝ) (A : Tensor) : Tensor := fun x => r x • A x
  have hReadScale (r : P → ℝ) (A : Tensor) (x : P) :
      read (scale r A) x = r x • read A x := by
    apply PiLp.ext
    intro i
    change read (scale r A) x i = r x * read A x i
    rw [hReadAt,hReadAt]
    change enc x (r x • A x 0) i.2 = _
    rw [map_smul]
    rfl
  let Read : Tensor →ₗ[ℝ] (P → Z) :=
    { toFun := read
      map_add' := by
        intro A B
        funext x
        apply PiLp.ext
        intro i
        change read (A+B) x i = read A x i + read B x i
        rw [hReadAt,hReadAt,hReadAt]
        change enc x (A x 0 + B x 0) i.2 = _
        rw [map_add]
        rfl
      map_smul' := by
        intro r A
        funext x
        exact hReadScale (fun _ => r) A x }
  have hReadInj (A B : Tensor) (x : P) (h : read A x = read B x) :
      A x = B x := by
    apply ContinuousMultilinearMap.ext
    intro z
    have he : z = 0 := Subsingleton.elim _ _
    rw [he]
    apply (enc x).injective
    apply PiLp.ext
    intro i
    have hA := hReadAt A x (Fin.elim0,i)
    have hB := hReadAt B x (Fin.elim0,i)
    exact hA.symm.trans ((congrArg (fun s : Z => s (Fin.elim0,i)) h).trans hB)
  have hOldAE (f : H) : Read (old f) =ᵐ[μ] fun x => S.weight x • f x :=
    ((hRep0 f).2).mono fun x hx => (hPoint0 f x).trans (congrArg (S.weight x • ·) hx)
  let chart (p : P) := extChartAt (𝓡 4) p
  let bundleChart (p : P) := trivializationAt ad Adj p
  let D (p : P) : Set (Model 4) := (chart p).target ∩ (chart p).symm ⁻¹' (bundleChart p).baseSet
  let coord (p : P) (A : Tensor) (x : P) : ad :=
    (bundleChart p ⟨x,A x 0⟩).2
  have hChartValue (p : P) (A : Tensor) (i : Fin 0 → Fin 4) (z : Model 4) :
      coord p A ((chart p).symm z) =
        (bundleChart p ⟨(chart p).symm z,
          A ((chart p).symm z) (fun j => chartFrame p z (i j))⟩).2 := by
    have he : (fun j : Fin 0 => chartFrame p z (i j)) = 0 :=
      Subsingleton.elim _ _
    rw [he]
  have hSmoothIff (A : Tensor) : CovariantSobolev.SmoothTensor ad A ↔
      ∀ p : P, ContDiffOn ℝ ∞ (coord p A ∘ (chart p).symm) (D p) := by
    constructor
    · intro h p
      apply (h p Fin.elim0).congr
      intro z _
      exact hChartValue p A Fin.elim0 z
    · intro h p i
      apply (h p).congr
      intro z _
      exact (hChartValue p A i z).symm
  have hCoordZero (p x : P) (hx : x ∈ (bundleChart p).baseSet) : coord p 0 x = 0 := by
    let T := (bundleChart p).continuousLinearEquivAt ℝ x hx
    change T (0 : Adj x) = 0
    exact T.map_zero
  have hCoordAdd (p x : P) (hx : x ∈ (bundleChart p).baseSet) (A B : Tensor) :
      coord p (A+B) x = coord p A x + coord p B x := by
    let T := (bundleChart p).continuousLinearEquivAt ℝ x hx
    change T (A x 0 + B x 0) = T (A x 0) + T (B x 0)
    exact T.map_add _ _
  have hCoordScale (p x : P) (hx : x ∈ (bundleChart p).baseSet) (r : P → ℝ) (A : Tensor) :
      coord p (scale r A) x = r x • coord p A x := by
    let T := (bundleChart p).continuousLinearEquivAt ℝ x hx
    change T (r x • A x 0) = r x • T (A x 0)
    exact T.map_smul _ _
  let smooth : Submodule ℝ Tensor :=
    { carrier := {A | CovariantSobolev.SmoothTensor ad A}
      zero_mem' := by
        apply (hSmoothIff 0).2
        intro p
        refine (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model 4 => (0 : ad)) (D p)).congr ?_
        intro z hz
        exact hCoordZero p ((chart p).symm z) hz.2
      add_mem' := by
        intro A B hA hB
        apply (hSmoothIff (A+B)).2
        intro p
        refine (((hSmoothIff A).1 hA p).add ((hSmoothIff B).1 hB p)).congr ?_
        intro z hz
        exact hCoordAdd p ((chart p).symm z) hz.2 A B
      smul_mem' := by
        intro r A hA
        apply (hSmoothIff (r • A)).2
        intro p
        refine ((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model 4 => r) (D p)).smul
          ((hSmoothIff A).1 hA p)).congr ?_
        intro z hz
        exact hCoordScale p ((chart p).symm z) hz.2 (fun _ => r) A }
  have hSmoothWeight (A : Tensor) (hA : CovariantSobolev.SmoothTensor ad A) :
      CovariantSobolev.SmoothTensor ad (scale S.weight A) := by
    apply (hSmoothIff _).2
    intro p
    have hw : ContDiffOn ℝ ∞ (S.weight ∘ (chart p).symm) (D p) :=
      (hWeightSmooth.comp_contMDiffOn ((contMDiffOn_extChartAt_symm (I := 𝓡 4) p).mono
        (fun _ hz => hz.1))).contDiffOn
    refine (hw.smul ((hSmoothIff A).1 hA p)).congr ?_
    intro z hz
    exact hCoordScale p ((chart p).symm z) hz.2 S.weight A
  have hUnique (A B : Tensor) (hA : A ∈ smooth) (hB : B ∈ smooth)
      (h : Read A =ᵐ[μ] Read B) : A = B := by
    have he : ∀ᵐ x ∂(μ : Measure P), A x = B x :=
      h.mono fun x hx => hReadInj A B x hx
    funext p
    let U : Set P := (chart p).source ∩ (bundleChart p).baseSet
    have hU : IsOpen U := (isOpen_extChartAt_source p).inter (bundleChart p).open_baseSet
    have hp : p ∈ U := ⟨mem_extChartAt_source p,mem_baseSet_trivializationAt _ _ p⟩
    have hm : MapsTo (chart p) U (D p) := by
      intro x hx
      refine ⟨(chart p).map_source hx.1,?_⟩
      change (chart p).symm (chart p x) ∈ (bundleChart p).baseSet
      rw [(chart p).left_inv hx.1]
      exact hx.2
    have hCont (T : Tensor) (hT : T ∈ smooth) : ContinuousOn (coord p T) U := by
      have hc : ContinuousOn (chart p) U :=
        (continuousOn_extChartAt (I := 𝓡 4) p).mono (fun _ hx => hx.1)
      refine (((hSmoothIff T).1 hT p).continuousOn.comp hc hm).congr ?_
      intro x hx
      change coord p T x = coord p T ((chart p).symm (chart p x))
      rw [(chart p).left_inv hx.1]
    have hEq : coord p A =ᵐ[(μ : Measure P).restrict U] coord p B := by
      apply ae_restrict_of_ae
      filter_upwards [he] with x hx
      change (bundleChart p ⟨x,A x 0⟩).2 = (bundleChart p ⟨x,B x 0⟩).2
      rw [hx]
    have hPoint := Measure.eqOn_open_of_ae_eq hEq hU (hCont A hA) (hCont B hB) hp
    apply ContinuousMultilinearMap.ext
    intro z
    rw [show z = 0 from Subsingleton.elim _ _]
    exact ((bundleChart p).continuousLinearEquivAt ℝ p hp.2).injective hPoint
  run_tac liftM (recordBoundary "LOCAL_SMOOTH_READ_POINTWISE_UNIQUENESS")
  obtain ⟨Phys,hPhysAE,hPhysSmooth⟩ := extend_smooth_read_choice μ Read smooth hUnique old
  have hActual (f : H) : Read (Phys f) =ᵐ[μ] fun x => S.weight x • f x :=
    (hPhysAE f).trans (hOldAE f)
  let unweight : (P → Z) →ₗ[ℝ] (P → Z) :=
    { toFun := fun f p => (S.weight p)⁻¹ • f p
      map_add' := by
        intro f h
        funext x
        exact smul_add _ _ _
      map_smul' := by
        intro r f
        funext x
        change (S.weight x)⁻¹ • (r • f x) = r • ((S.weight x)⁻¹ • f x)
        exact smul_comm _ _ _ }
  let Rep := unweight.comp (Read.comp Phys)
  have hRep (f : H) : MemLp (Rep f) 2 μ ∧ (Rep f : P → Z) =ᵐ[μ] fun x => f x := by
    have hRepAE : (Rep f : P → Z) =ᵐ[μ] fun x => f x := by
      filter_upwards [hActual f] with x hx
      change Read (Phys f) x = S.weight x • f x at hx
      change (S.weight x)⁻¹ • Read (Phys f) x = f x
      rw [hx,smul_smul,inv_mul_cancel₀ (hWeightPos x).1.ne',one_smul]
    exact ⟨(Lp.memLp f).ae_eq hRepAE.symm,hRepAE⟩
  have hPhysExact (f : H) (T : Tensor) (hT : CovariantSobolev.SmoothTensor ad T)
      (hTread : (fun p : P => read T p) =ᵐ[μ] fun p => S.weight p • f p) :
      Phys f = T := hPhysSmooth f T hT (hTread.trans (hOldAE f).symm)
  refine ⟨Rep,Phys,hRep,?_,?_,?_,hPhysExact,?_⟩
  · intro f h r
    rw [map_add,map_smul]
  · intro f x
    change Read (Phys f) x = S.weight x • ((S.weight x)⁻¹ • Read (Phys f) x)
    rw [smul_smul,mul_inv_cancel₀ (hWeightPos x).1.ne',one_smul]
  · intro k a
    exact hActual (z0 k a)
  · intro k a
    let z : H := z0 k (ASDDomains.ofCore E J S.atlas g μ Aref Dref 0 k a)
    let A : Tensor := a.val.val
    have hReadCore : (fun x : P => z x) =ᵐ[μ] Read A := by
      have hKernel : (fun x : P => z x) =ᵐ[μ]
          CovariantSobolev.weightedJet ad g Dref.val b (fun _ => 1) A 0 :=
        (a.val.property.2 (0 : Fin (k+1))).coeFn_toLp
      refine hKernel.mono fun x hx => hx.trans ?_
      apply PiLp.ext
      intro i
      change 1 * CovariantSobolev.metricFiberCoefficient ad b x
        (CovariantSobolev.jetAt ad g Dref.val A 0 x
          (fun j => CovariantSobolev.metricFrame g x (i.1 j))) i.2 = read A x i
      have hjet : CovariantSobolev.jetAt ad g Dref.val A 0 x
          (fun j => CovariantSobolev.metricFrame g x (i.1 j)) = A x 0 := by
        have hEmpty : (fun j : Fin 0 => CovariantSobolev.metricFrame g x (i.1 j)) = 0 :=
          Subsingleton.elim _ _
        simpa only [CovariantSobolev.jetAt,CovariantSobolev.iteratedCovariantJet,FiberBundle.extend_apply_self]
          using congrArg (A x) hEmpty
      calc
        _ = CovariantSobolev.metricFiberCoefficient ad b x (A x 0) i.2 := by rw [hjet,one_mul]
        _ = enc x (A x 0) i.2 :=
          (congrArg (fun s : Coeff => s i.2)
            (congrFun (CFCMetricReadout.originalFiberIsometry_full_value (n := 4) (V := Adj) ad x b)
              (A x 0))).symm
        _ = read A x i := (hReadAt A x i).symm
    apply hPhysExact z (scale S.weight A) (hSmoothWeight A a.val.property.1)
    filter_upwards [hReadCore] with x hx
    exact (hReadScale S.weight A x).trans (congrArg (S.weight x • ·) hx.symm)

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDLinearScalarRepresentativesPreserveEveryActualSmoothCoreValue
