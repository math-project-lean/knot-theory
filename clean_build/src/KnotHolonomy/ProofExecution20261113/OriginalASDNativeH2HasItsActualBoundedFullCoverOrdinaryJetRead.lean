import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarJetsControlTheSameThreeFullCoverDerivatives
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 340000
set_option maxHeartbeats 17000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead

universe u

open KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
open KnotHolonomy.ProofExecution20261113.OriginalASDNativeScalarJetsControlTheSameThreeFullCoverDerivatives
open KnotHolonomy.ProofExecution20261113.OriginalASDScalarFullAxisMeasuredJetClosureReturnsToItsActualH2Domain
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1180:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_df439ef94660_B1180_BOUNDARIES.log" .append fun out => do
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
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  let μ := S.measure;
  S.GeometryConditions →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    ∀ (q : P) (Q : Set (Model 4)), IsCompact Q → Q ⊆ U →
    let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2;
    let Jnative := ASDDomains.JetSpace μ 0 2;
    let Xnative := ASDDomains.SobolevJetSet E J S.atlas g μ Aref Dref 0 2;
    let Cf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Model 4) ad;
    let muQ := (volume : Measure (Model 4)).restrict Q;
    let L := Lp Cf 2 muQ;
    let Z := L × ((Fin 4 → L) × (Fin 4 → Fin 4 → L));
    ∀ X : Submodule ℝ Jnative, (X : Set Jnative) = Xnative →
      ∃ D > (0 : ℝ), ∃ read : X →L[ℝ] Z,
        (∀ x : X, ‖read x‖ ≤ D * ‖x.val‖) ∧
        ∀ (a : Core) (x : X),
          x.val = ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2 a →
          ∀ theta : Model 4 → Cf, ContDiffOn ℝ ∞ theta U →
            (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : Fin 0 → Model 4),
              theta z.val v = C.fiberIsometry z
                (a.val.val (ASDAdjoint.coverPoint ν C.chart z)
                  (fun i => ASDAdjoint.coverTangent ν C.chart z (v i)))) →
            (fun z : Model 4 => (read x).1 z) =ᵐ[muQ] theta ∧
            (∀ i : Fin 4, (fun z : Model 4 => (read x).2.1 i z) =ᵐ[muQ]
              (fun z => fderiv ℝ theta z (dir i))) ∧
            ∀ i j : Fin 4, (fun z : Model 4 => (read x).2.2 i j z) =ᵐ[muQ]
              (fun z => fderiv ℝ (fun y => fderiv ℝ theta y (dir j)) z (dir i))

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"


section LinearRead

variable {A Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private theorem bounded_read_on_native_closure (W : Submodule ℝ (A × Y))
    (X : Submodule ℝ A) (hX : (X : Set A) = closure {a | ∃ y, (a,y) ∈ W})
    (C : ℝ) (hC : ∀ w : W, ‖w.val.2‖ ≤ C * ‖w.val.1‖) :
    ∃ R : X →L[ℝ] Y, (∀ x : X, ‖R x‖ ≤ C * ‖x.val‖) ∧
      ∀ (x : X) (y : Y), (x.val,y) ∈ W → R x = y := by
  let pr : W →ₗ[ℝ] A := (LinearMap.fst ℝ A Y).comp W.subtype
  let out : W →ₗ[ℝ] Y := (LinearMap.snd ℝ A Y).comp W.subtype
  let incl : W →ₗ[ℝ] X := pr.codRestrict X fun w => by
    rw [← SetLike.mem_coe, hX]
    exact subset_closure ⟨w.val.2,w.property⟩
  have hd : DenseRange incl := by
    intro x
    rw [closure_subtype]
    have hx : x.val ∈ closure {a | ∃ y, (a,y) ∈ W} := by
      rw [← hX]
      exact x.property
    apply closure_mono _ hx
    intro a ha
    obtain ⟨y,hy⟩ := ha
    let w : W := ⟨(a,y),hy⟩
    exact ⟨incl w,⟨w,rfl⟩,rfl⟩
  have hN (w : W) : ‖out w‖ ≤ C * ‖incl w‖ := hC w
  let R := out.extendOfNorm incl
  refine ⟨R, fun x => LinearMap.norm_extendOfNorm_apply_le hd C hN x, ?_⟩
  intro x y hxy
  let w : W := ⟨(x.val,y),hxy⟩
  have hx : incl w = x := Subtype.ext rfl
  rw [← hx]
  exact LinearMap.extendOfNorm_eq hd ⟨C,hN⟩ w

end LinearRead

run_cmd recordBoundary "LINEAR_READ_EXTENSION_ON_LITERAL_CORE_CLOSURE"

private abbrev V := Model 4
private abbrev direction (i : Fin 4) : V := EuclideanSpace.single i (1 : ℝ)
private abbrev Tensor := OriginalCoverTensorSpace 0

private def d1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (i : Fin 4) : V → F := fun z => fderiv ℝ f z (direction i)
private def d2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (i j : Fin 4) : V → F := d1 (d1 f j) i

private theorem d1_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f : V → F} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (d1 f i) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private theorem d1_eq_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f g : V → F} (hfg : EqOn f g U) (i : Fin 4) :
    EqOn (d1 f i) (d1 g i) U := by
  intro z hz
  have hh : ∀ᶠ x in 𝓝 z, x ∈ U := hU.mem_nhds hz
  have he : f =ᶠ[𝓝 z] g := hh.mono hfg
  exact congrArg (fun p : V →L[ℝ] F => p (direction i)) he.fderiv_eq

private theorem d1_add_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f g : V → F}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (i : Fin 4) :
    EqOn (d1 (f+g) i) (d1 f i + d1 g i) U := by
  intro z hz
  have hf' := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hg' := (hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  change fderiv ℝ (f+g) z (direction i) = _
  rw [fderiv_add hf' hg']
  rfl

private theorem d1_smul_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set V} (hU : IsOpen U) {f : V → F}
    (hf : ContDiffOn ℝ ∞ f U) (c : ℝ) (i : Fin 4) :
    EqOn (d1 (c • f) i) (c • d1 f i) U := by
  intro z hz
  have hf' := (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  change fderiv ℝ (c • f) z (direction i) = _
  rw [fderiv_const_smul hf' c]
  rfl

private abbrev Slots (F : Type*) [NormedAddCommGroup F] (μ : Measure V) :=
  Lp F 2 μ × ((Fin 4 → Lp F 2 μ) × (Fin 4 → Fin 4 → Lp F 2 μ))

private def JetRel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure V) (theta : V → F) (y : Slots F μ) : Prop :=
  (fun z => y.1 z) =ᵐ[μ] theta ∧
  (∀ i, (fun z => y.2.1 i z) =ᵐ[μ] d1 theta i) ∧
  ∀ i j, (fun z => y.2.2 i j z) =ᵐ[μ] d2 theta i j

private theorem aeOnQ {F : Type*} {Q U : Set V} (hQ : MeasurableSet Q) (hQU : Q ⊆ U)
    {f g : V → F} (hfg : EqOn f g U) :
    f =ᵐ[(volume : Measure V).restrict Q] g :=
  (ae_restrict_mem (μ := (volume : Measure V)) hQ).mono (fun _ hz => hfg (hQU hz))

private theorem jetRel_congr {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U Q : Set V} (hU : IsOpen U) (hQ : MeasurableSet Q) (hQU : Q ⊆ U)
    {f g : V → F} {y : Slots F ((volume : Measure V).restrict Q)}
    (hfg : EqOn f g U) (hy : JetRel ((volume : Measure V).restrict Q) f y) :
    JetRel ((volume : Measure V).restrict Q) g y :=
  ⟨hy.1.trans (aeOnQ hQ hQU hfg),fun i => (hy.2.1 i).trans
      (aeOnQ hQ hQU (d1_eq_on hU hfg i)),
    fun i j => (hy.2.2 i j).trans (aeOnQ hQ hQU (d1_eq_on hU (d1_eq_on hU hfg j) i))⟩

private theorem jetRel_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U Q : Set V} (hU : IsOpen U) (hQ : MeasurableSet Q) (hQU : Q ⊆ U)
    {f g : V → F} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {x y : Slots F ((volume : Measure V).restrict Q)}
    (hx : JetRel ((volume : Measure V).restrict Q) f x)
    (hy : JetRel ((volume : Measure V).restrict Q) g y) :
    JetRel ((volume : Measure V).restrict Q) (f+g) (x+y) := by
  refine ⟨(Lp.coeFn_add ..).trans (hx.1.add hy.1), ?_, ?_⟩
  · intro i
    exact (Lp.coeFn_add ..).trans ((hx.2.1 i).add (hy.2.1 i)) |>.trans
      (aeOnQ hQ hQU (d1_add_on hU hf hg i)).symm
  · intro i j
    have he : EqOn (d2 (f+g) i j) (d2 f i j + d2 g i j) U :=
      (d1_eq_on hU (d1_add_on hU hf hg j) i).trans
        (d1_add_on hU (d1_on hU hf j) (d1_on hU hg j) i)
    exact ((Lp.coeFn_add ..).trans ((hx.2.2 i j).add (hy.2.2 i j))).trans
      (aeOnQ hQ hQU he).symm

private theorem jetRel_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U Q : Set V} (hU : IsOpen U) (hQ : MeasurableSet Q) (hQU : Q ⊆ U)
    {f : V → F} (hf : ContDiffOn ℝ ∞ f U) (c : ℝ)
    {x : Slots F ((volume : Measure V).restrict Q)}
    (hx : JetRel ((volume : Measure V).restrict Q) f x) :
    JetRel ((volume : Measure V).restrict Q) (c • f) (c • x) := by
  refine ⟨(Lp.coeFn_smul c _).trans (hx.1.const_smul c), ?_, ?_⟩
  · intro i
    exact ((Lp.coeFn_smul c _).trans ((hx.2.1 i).const_smul c)).trans
      (aeOnQ hQ hQU (d1_smul_on hU hf c i)).symm
  · intro i j
    have he : EqOn (d2 (c • f) i j) (c • d2 f i j) U :=
      (d1_eq_on hU (d1_smul_on hU hf c j) i).trans (d1_smul_on hU (d1_on hU hf j) c i)
    exact ((Lp.coeFn_smul c _).trans ((hx.2.2 i j).const_smul c)).trans
      (aeOnQ hQ hQU he).symm

private theorem compact_slot_mem {F : Type*} [NormedAddCommGroup F]
    {Q U : Set V} (hQ : IsCompact Q) (hQU : Q ⊆ U) {f : V → F} (hf : ContinuousOn f U) :
    MemLp f 2 ((volume : Measure V).restrict Q) := by
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (hf.mono hQU)
  let : IsFiniteMeasure ((volume : Measure V).restrict Q) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt (hQ.measure_lt_top (μ := (volume : Measure V))))
  exact MemLp.of_bound ((hf.mono hQU).aestronglyMeasurable hQ.measurableSet) M
    ((ae_restrict_mem (μ := (volume : Measure V)) hQ.measurableSet).mono hM)

private theorem measure_slot_witness {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U Q : Set V} (hU : IsOpen U) (hQ : IsCompact Q) (hQU : Q ⊆ U)
    {theta : V → F} (hs : ContDiffOn ℝ ∞ theta U) :
    ∃ y : Slots F ((volume : Measure V).restrict Q), JetRel ((volume : Measure V).restrict Q) theta y := by
  let m0 := compact_slot_mem hQ hQU hs.continuousOn
  let m1 (i : Fin 4) := compact_slot_mem hQ hQU (d1_on hU hs i).continuousOn
  let m2 (i j : Fin 4) := compact_slot_mem hQ hQU (d1_on hU (d1_on hU hs j) i).continuousOn
  exact ⟨⟨m0.toLp theta,fun i => (m1 i).toLp _,fun i j => (m2 i j).toLp _⟩,
    m0.coeFn_toLp,(fun i => (m1 i).coeFn_toLp),fun i j => (m2 i j).coeFn_toLp⟩

run_cmd recordBoundary "ALL_21_SLOTS_MEASURABLE_LINEAR_AND_GERM_LOCAL"



private theorem same_lift_on_open_set {F : Type*} [NormedAddCommGroup F]
    {A U : Set V} (hU : IsOpen U)
    (hAE : ∀ᵐ z ∂((volume : Measure V).restrict U), z ∈ A)
    {f g : V → F} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : EqOn f g A) : EqOn f g U :=
  Measure.eqOn_open_of_ae_eq (hAE.mono fun _ hz => he hz) hU hf hg

private theorem native_component_norm_sum {P : Type*} [MeasurableSpace P]
    {F : Fin 3 → Type*} [∀ j, NormedAddCommGroup (F j)] (μ : Measure P)
    (v : PiLp 2 (fun j => Lp (F j) 2 μ))
    (f : ∀ j, P → F j) (hf : ∀ j, MemLp (f j) 2 μ)
    (hv : ∀ j, (fun p => v j p) =ᵐ[μ] f j) :
    MemLp (fun p => ∑ j, ‖f j p‖) 2 μ ∧
      eLpNorm (fun p => ∑ j, ‖f j p‖) 2 μ ≤ (3 : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
  have hmem : MemLp (fun p => ∑ j, ‖f j p‖) 2 μ :=
    memLp_finsetSum' Finset.univ (fun j _ => (hf j).norm)
  have hslot (j : Fin 3) : eLpNorm (fun p => ‖f j p‖) 2 μ ≤ ENNReal.ofReal ‖v‖ := by
    rw [eLpNorm_norm _ (hf j).aestronglyMeasurable, ← eLpNorm_congr_ae (hv j),
      ← Lp.enorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le v j)
  refine ⟨hmem, ?_⟩
  calc
    _ ≤ ∑ j : Fin 3, eLpNorm (fun p => ‖f j p‖) 2 μ := by
      have hs := eLpNorm_sum_le (μ := μ) (s := (Finset.univ : Finset (Fin 3)))
        (f := fun j p => ‖f j p‖) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      have he : (∑ j : Fin 3, fun p => ‖f j p‖) = (fun p => ∑ j : Fin 3, ‖f j p‖) :=
        funext fun p => Finset.sum_apply p _ _
      exact he ▸ hs
    _ ≤ ∑ _ : Fin 3, ENNReal.ofReal ‖v‖ := Finset.sum_le_sum fun j _ => hslot j
    _ = _ := by simp [nsmul_eq_mul]

private theorem ordinary_bound_from_pullback {F : Type*} [NormedAddCommGroup F]
    {A Q : Set V} (hA : MeasurableSet A) (QinA : ∀ᵐ z ∂((volume : Measure V).restrict Q), z ∈ A)
    (a : Lp F 2 ((volume : Measure V).restrict Q)) (f : V → F)
    (ha : (fun z => a z) =ᵐ[(volume : Measure V).restrict Q] f)
    (g : A → ℝ) {c C n : ℝ} (hC : 0 ≤ C) (hn : 0 ≤ n)
    (hg : eLpNorm g 2 (Measure.comap (Subtype.val : A → V) ((volume : Measure V).restrict Q))
      ≤ ENNReal.ofReal C * ENNReal.ofReal n)
    (hb : ∀ᵐ z ∂(Measure.comap (Subtype.val : A → V) ((volume : Measure V).restrict Q)),
      ‖f z.val‖ ≤ c * ‖g z‖)
    (hc : 0 ≤ c) : ‖a‖ ≤ c * C * n := by
  let μ := (volume : Measure V).restrict Q
  let ν := Measure.comap (Subtype.val : A → V) μ
  let ι : A → V := Subtype.val
  have hEmb := MeasurableEmbedding.subtype_coe hA
  have hMap : Measure.map ι ν = μ := by
    rw [map_comap_subtype_coe hA, Measure.restrict_eq_self_of_ae_mem QinA]
  have hm : AEStronglyMeasurable f μ := (Lp.memLp a).aestronglyMeasurable.congr ha
  have hm' : AEStronglyMeasurable (f ∘ ι) ν :=
    hEmb.aestronglyMeasurable_map_iff.mp (hMap.symm ▸ hm)
  have he : eLpNorm f 2 μ = eLpNorm (f ∘ ι) 2 ν := by
    rw [← hMap, hEmb.eLpNorm_map_measure]
  have hp : eLpNorm (f ∘ ι) 2 ν ≤ ENNReal.ofReal c * eLpNorm g 2 ν :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm' hb 2
  have hfin : ENNReal.ofReal c * (ENNReal.ofReal C * ENNReal.ofReal n) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hen : eLpNorm f 2 μ ≤ ENNReal.ofReal c * (ENNReal.ofReal C * ENNReal.ofReal n) :=
    he.trans_le (hp.trans (mul_le_mul' le_rfl hg))
  have hr := ENNReal.toReal_mono hfin hen
  rw [← eLpNorm_congr_ae ha, ← Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal hn] at hr
  rwa [← mul_assoc] at hr

private theorem all_slots_le {F : Type*} [NormedAddCommGroup F]
    (μ : Measure V) (y : Slots F μ) {r : ℝ} (hr : 0 ≤ r)
    (h0 : ‖y.1‖ ≤ r) (h1 : ∀ i, ‖y.2.1 i‖ ≤ r) (h2 : ∀ i j, ‖y.2.2 i j‖ ≤ r) :
    ‖y‖ ≤ r := by
  rw [Prod.norm_def, max_le_iff]
  refine ⟨h0, ?_⟩
  rw [Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg hr).2 h1,
    (pi_norm_le_iff_of_nonneg hr).2 fun i => (pi_norm_le_iff_of_nonneg hr).2 (h2 i)⟩

private def nativeCoreName (leaf : String) : Lean.Name :=
  (Lean.Name.mkNum `_private.KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace 0).append
    (Lean.Name.str `KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace leaf)

-- Exact algebraic operations and their jet-map laws in the frozen native parent closure.
local macro "nativeCoreAdd" : term => pure (Lean.mkIdent (nativeCoreName "core_add"))
local macro "nativeCoreSmul" : term => pure (Lean.mkIdent (nativeCoreName "core_smul"))
local macro "nativeJetAdd" : term => pure (Lean.mkIdent (nativeCoreName "jetMap_add"))
local macro "nativeJetSmul" : term => pure (Lean.mkIdent (nativeCoreName "jetMap_smul"))

run_cmd recordBoundary "NATIVE_COMPONENT_L2_NORMS_AND_NULL_AXIS_TRANSPORT"


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem same_completed_native_H2_has_its_literal_bounded_twenty_one_chart_jet_read : literalOriginalJudgment.{u} := by

  unfold literalOriginalJudgment
  classical
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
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
  dsimp only
  intro hS s q Q hQ hQU X hX
  run_tac liftM (recordBoundary "ACTUAL_NATIVE_CHART_AND_H2_CARRIER")
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let Aref := S.reference.val.val
  let Dref := S.nativeAdjoint
  let C := S.atlas.charts s
  let U := ASDGeometry.uniformizingSource G ν C.chart
  let A : Set V := ASDAdjoint.OffAxisSource (G := G) ν C.chart
  let μQ := (volume : Measure V).restrict Q
  let νQ := Measure.comap (Subtype.val : A → V) μQ
  let point : A → P := ASDAdjoint.coverPoint ν C.chart
  let L := Slots Tensor μQ
  let N := ASDDomains.JetSpace μ 0 2
  let Core := ASDDomains.OrbifoldCore E J S.atlas g μ Aref Dref 0 2
  let embed : Core → N := ASDDomains.jetMap E J S.atlas g μ Aref Dref 0 2
  let T (a : Core) : ASDAdjoint.CovariantTensor E 0 := a.val.val
  let lifted (a : Core) (theta : V → Tensor) : Prop :=
    ContDiffOn ℝ ∞ theta U ∧
    ∀ (z : A) (vs : Fin 0 → V), theta z.val vs = C.fiberIsometry z
      (T a (point z) (fun i => ASDAdjoint.coverTangent ν C.chart z (vs i)))
  have liftExists (a : Core) : ∃ theta, lifted a theta := by
    obtain ⟨theta,hθ,hr,_⟩ := a.property s
    exact ⟨theta,hθ,hr⟩
  have hU : IsOpen U := ASDGeometry.uniformizingSource_isOpen G ν C.chart
  have hA : IsOpen A := original_off_axis_source_isOpen G ν C.chart
  have fullAxis {B : Set V} (hB : MeasurableSet B) (hBU : B ⊆ U) :
      ∀ᵐ z ∂((volume : Measure V).restrict B), z ∈ A := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) hB,
      ae_restrict_of_ae original_normal_axis_ae_nonzero] with z hz hnormal
    change z ∈ ASDAdjoint.OffAxisSource (G := G) ν C.chart
    rw [original_off_axis_source_eq]
    exact ⟨hBU hz, hnormal⟩
  have hQUa : ∀ᵐ z ∂μQ, z ∈ A := fullAxis hQ.measurableSet hQU
  have hQmap : Measure.map (Subtype.val : A → V) νQ = μQ := by
    rw [map_comap_subtype_coe hA.measurableSet, Measure.restrict_eq_self_of_ae_mem hQUa]
  have hQoff : ∀ᵐ z : A ∂νQ, z.val ∈ Q := by
    apply (MeasurableEmbedding.subtype_coe hA.measurableSet).ae_map_iff.mp
    rw [hQmap]
    exact ae_restrict_mem hQ.measurableSet
  run_tac liftM (recordBoundary "SAME_NULL_AXIS_REMOVED_AND_CHART_LIFT_EXISTS")
  let hasPull (chart : ASDGeometry.AdaptedNormalChart G) : Prop :=
    ∀ B : Set V, IsCompact B → B ⊆ ASDGeometry.uniformizingSource G ν chart →
      let A' : Set V := ASDAdjoint.OffAxisSource (G := G) ν chart
      let νB := Measure.comap (Subtype.val : A' → V) ((volume : Measure V).restrict B)
      ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ f : P → ℝ, MemLp f 2 μ →
        eLpNorm (f ∘ ASDAdjoint.coverPoint ν chart) 2 νB ≤ D ^ (1/2 : ℝ) * eLpNorm f 2 μ
  have hChart : C.chart = S.metricData.normalCharts s := hS.atlasReduction.1 s
  have hMetric : hasPull (S.metricData.normalCharts s) := by
    obtain ⟨_,_,hs⟩ := actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2
      S hS s q
    intro B hB hBU
    obtain ⟨D,_,hD,_,h⟩ := hs B hB hBU
    have hp := (h ℝ).1
    exact ⟨D,hD,fun f hf => (hp f hf).2⟩
  have hAtlas : hasPull C.chart := hChart.symm ▸ hMetric
  obtain ⟨Dm,hDm,hpull⟩ := hAtlas Q hQ hQU
  run_tac liftM (recordBoundary "ACTUAL_B1175_SAME_NATIVE_MEASURE_BOUND")
  let r := Dm ^ (1/2 : ℝ)
  have hr : r ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hDm
  let M := r.toReal * 3 + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hrM : r * 3 ≤ ENNReal.ofReal M := by
    calc
      _ = ENNReal.ofReal (r.toReal * 3) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hr]
        norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by norm_num))
  let actualJet (a : Core) (j : Fin 3) :=
    CovariantSobolev.weightedJet ASDAdjoint.AdjointModel g Dref.val ASDDomains.coefficientBasis
      (fun _ => 1) (T a) j.val
  let nativeSum (a : Core) (p : P) := ∑ j, ‖actualJet a j p‖
  have hn (a : Core) :
      MemLp (nativeSum a) 2 μ ∧ eLpNorm (nativeSum a) 2 μ ≤ 3 * ENNReal.ofReal ‖embed a‖ := by
    refine native_component_norm_sum μ (embed a) (actualJet a) (fun j => a.val.property.2 j) ?_
    intro j
    exact (a.val.property.2 j).coeFn_toLp
  have hPullNorm (a : Core) :
      eLpNorm (nativeSum a ∘ point) 2 νQ ≤ ENNReal.ofReal M * ENNReal.ofReal ‖embed a‖ := by
    calc
      _ ≤ r * eLpNorm (nativeSum a) 2 μ := hpull (nativeSum a) (hn a).1
      _ ≤ r * (3 * ENNReal.ofReal ‖embed a‖) := mul_le_mul' le_rfl (hn a).2
      _ = (r * 3) * ENNReal.ofReal ‖embed a‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul' hrM le_rfl
  run_tac liftM (recordBoundary "EXACT_THREE_NATIVE_L2_REPRESENTATIVES_AND_NORM")
  obtain ⟨B,hB,hpoint⟩ := actual_native_three_scalar_jets_bound_the_same_full_cover_derivatives
    S hS s Q hQ hQU
  run_tac liftM (recordBoundary "ACTUAL_B1178_SAME_VALUE_GRADIENT_AND_HESSIAN_BOUND")
  let c := B * M
  have hc : 0 < c := mul_pos hB hM
  have localBound (a : Core) (theta : V → Tensor) (y : L)
      (hθ : lifted a theta) (hy : JetRel μQ theta y) : ‖y‖ ≤ c * ‖embed a‖ := by
    have hp (z : A) (hz : z.val ∈ Q) :
        ‖theta z.val‖ + (∑ i, ‖d1 theta i z.val‖) + (∑ i, ∑ j, ‖d2 theta i j z.val‖) ≤
          B * nativeSum a (point z) :=
      hpoint (T a) theta a.val.property.1 hθ.1 hθ.2 z hz
    have hn1 (z : V) : 0 ≤ ∑ i, ‖d1 theta i z‖ :=
      Finset.sum_nonneg fun i _ => norm_nonneg (d1 theta i z)
    have hn2 (z : V) : 0 ≤ ∑ i, ∑ j, ‖d2 theta i j z‖ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg (d2 theta i j z)
    have hnG (z : A) : ‖(nativeSum a ∘ point) z‖ = nativeSum a (point z) :=
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have component (v : Lp Tensor 2 μQ) (f : V → Tensor) (hf : (fun x => v x) =ᵐ[μQ] f)
        (hv : ∀ z : A, z.val ∈ Q → ‖f z.val‖ ≤ B * nativeSum a (point z)) :
        ‖v‖ ≤ c * ‖embed a‖ := by
      refine ordinary_bound_from_pullback hA.measurableSet hQUa v f hf (nativeSum a ∘ point)
        hM.le (norm_nonneg _) (hPullNorm a) ?_ hB.le
      exact hQoff.mono fun z hz => (hv z hz).trans_eq (congrArg (B * ·) (hnG z)).symm
    refine all_slots_le μQ y (mul_nonneg hc.le (norm_nonneg _)) ?_ ?_ ?_
    · apply component y.1 theta hy.1
      intro z hz
      exact ((le_add_of_nonneg_right (hn1 z.val)).trans
        (le_add_of_nonneg_right (hn2 z.val))).trans (hp z hz)
    · intro i
      apply component (y.2.1 i) (d1 theta i) (hy.2.1 i)
      intro z hz
      have h_i : ‖d1 theta i z.val‖ ≤ ∑ k, ‖d1 theta k z.val‖ :=
        Finset.single_le_sum (fun k _ => norm_nonneg (d1 theta k z.val)) (Finset.mem_univ i)
      exact (h_i.trans ((le_add_of_nonneg_left (norm_nonneg (theta z.val))).trans
        (le_add_of_nonneg_right (hn2 z.val)))).trans (hp z hz)
    · intro i j
      apply component (y.2.2 i j) (d2 theta i j) (hy.2.2 i j)
      intro z hz
      have h_j : ‖d2 theta i j z.val‖ ≤ ∑ l, ‖d2 theta i l z.val‖ :=
        Finset.single_le_sum (fun l _ => norm_nonneg (d2 theta i l z.val)) (Finset.mem_univ j)
      have h_i : (∑ l, ‖d2 theta i l z.val‖) ≤ ∑ k, ∑ l, ‖d2 theta k l z.val‖ :=
        Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg (d2 theta k l z.val))
          (Finset.mem_univ i)
      exact ((h_j.trans h_i).trans (le_add_of_nonneg_left (add_nonneg (norm_nonneg (theta z.val)) (hn1 z.val)))).trans (hp z hz)
  run_tac liftM (recordBoundary "UNIFORM_NATIVE_NORM_BOUND_FOR_ALL_21_LP_SLOTS")
  let addCore : Core → Core → Core := nativeCoreAdd E J S.atlas g μ Aref Dref 0 2
  let smulCore : ℝ → Core → Core := nativeCoreSmul E J S.atlas g μ Aref Dref 0 2
  have addValue (a b : Core) : T (addCore a b) = T a + T b := rfl
  have smulValue (k : ℝ) (a : Core) : T (smulCore k a) = k • T a := rfl
  have addJet (a b : Core) : embed (addCore a b) = embed a + embed b :=
    nativeJetAdd E J S.atlas g μ Aref Dref 0 2 a b
  have smulJet (k : ℝ) (a : Core) : embed (smulCore k a) = k • embed a :=
    nativeJetSmul E J S.atlas g μ Aref Dref 0 2 k a
  run_tac liftM (recordBoundary "FROZEN_NATIVE_CORE_LINEAR_OPERATIONS_TYPED")
  have addLift (a b : Core) (f h : V → Tensor) (hf : lifted a f) (hh : lifted b h) :
      lifted (addCore a b) (f + h) := by
    refine ⟨hf.1.add hh.1, ?_⟩
    intro z vs
    change f z.val vs + h z.val vs = _
    rw [hf.2 z vs, hh.2 z vs, addValue, Pi.add_apply, _root_.add_apply, map_add]
  have smulLift (k : ℝ) (a : Core) (f : V → Tensor) (hf : lifted a f) :
      lifted (smulCore k a) (k • f) := by
    refine ⟨hf.1.const_smul k, ?_⟩
    intro z vs
    change k • f z.val vs = _
    rw [hf.2 z vs, smulValue, Pi.smul_apply, _root_.smul_apply, map_smul]
  let Rep (p : N × L) := ∃ a : Core, embed a = p.1 ∧
    ∃ theta, lifted a theta ∧ JetRel μQ theta p.2
  have fullRep (a : Core) : ∃ y : L, Rep (embed a,y) := by
    obtain ⟨θ,hθ⟩ := liftExists a
    obtain ⟨y,hy⟩ := measure_slot_witness hU hQ hQU hθ.1
    exact ⟨y,a,rfl,θ,hθ,hy⟩
  have repBound {p : N × L} (hp : Rep p) : ‖p.2‖ ≤ c * ‖p.1‖ := by
    obtain ⟨a,ha,θ,hθ,hy⟩ := hp
    rw [← ha]
    exact localBound a θ p.2 hθ hy
  have repZero : Rep (0,0) := by
    obtain ⟨a,ha⟩ : (0 : N) ∈ Set.range embed :=
      AdjointCoreSubspace.jetRange_zero E J S.atlas g μ Aref Dref 0 2
    obtain ⟨y,hy⟩ := fullRep a
    have hnorm : ‖y‖ ≤ 0 := by simpa only [ha,norm_zero,mul_zero] using repBound hy
    have h0 : y = 0 := norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
    rwa [ha,h0] at hy
  let W : Submodule ℝ (N × L) :=
    { carrier := {p | Rep p}
      zero_mem' := repZero
      add_mem' := by
        intro p p' hp hq
        obtain ⟨a,ha,f,hf,hx⟩ := hp
        obtain ⟨b,hb,t,ht,hy⟩ := hq
        exact ⟨addCore a b,(addJet a b).trans (congrArg₂ (·+·) ha hb),f+t,
          addLift a b f t hf ht,jetRel_add hU hQ.measurableSet hQU hf.1 ht.1 hx hy⟩
      smul_mem' := by
        intro k p hp
        obtain ⟨a,ha,f,hf,hv⟩ := hp
        exact ⟨smulCore k a,(smulJet k a).trans (congrArg (k • ·) ha),k • f,
          smulLift k a f hf,jetRel_smul hU hQ.measurableSet hQU hf.1 k hv⟩ }
  have hFirstRange : {x : N | ∃ y : L, (x,y) ∈ W} = Set.range embed := by
    ext x
    constructor
    · rintro ⟨y,a,ha,_,_,_⟩
      exact ⟨a,ha⟩
    · rintro ⟨a,rfl⟩
      exact fullRep a
  have hXclosure : (X : Set N) = closure {x : N | ∃ y : L, (x,y) ∈ W} := by
    rw [hFirstRange]
    exact hX
  obtain ⟨read,hread,heq⟩ := bounded_read_on_native_closure W X hXclosure c
    (fun w => repBound w.property)
  run_tac liftM (recordBoundary "BOUNDED_EXTENSION_ON_ACTUAL_DENSE_NATIVE_CORE")
  refine ⟨c,hc,read,hread,?_⟩
  intro a x hx θ hθ htheta
  obtain ⟨phi,hphi⟩ := liftExists a
  obtain ⟨y,hy⟩ := measure_slot_witness hU hQ hQU hphi.1
  have hy' : (x.val,y) ∈ W := ⟨a,hx.symm,phi,hphi,hy⟩
  have hSame : EqOn phi θ U := same_lift_on_open_set hU (fullAxis hU.measurableSet (Subset.rfl))
    hphi.1.continuousOn hθ.continuousOn (by
      intro z hz
      let az : A := ⟨z,hz⟩
      apply ContinuousMultilinearMap.ext
      intro v
      exact (hphi.2 az v).trans (htheta az v).symm)
  rw [heq x y hy']
  exact jetRel_congr hU hQ.measurableSet hQU hSame hy
  run_tac liftM (recordBoundary "SAME_ALL_ORDINARY_CHART_JETS_ON_EVERY_ORIGINAL_LIFT")


run_cmd recordBoundary "SOURCE_EOF"
#print axioms same_completed_native_H2_has_its_literal_bounded_twenty_one_chart_jet_read

end KnotHolonomy.ProofExecution20261113.OriginalASDNativeH2HasItsActualBoundedFullCoverOrdinaryJetRead
