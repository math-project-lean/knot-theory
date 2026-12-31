import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport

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

open KnotHolonomy.Family.KnotComplement

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndHasItsPureSpatialTimeProductChart

private def recordBoundary (stage : String) : IO Unit := do
  let text := s!"B1068_BOUNDARY {stage} {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn text
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_39175664adc0_B1068_LIVE.log" .append fun log => do
      log.putStrLn text
      log.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.style.haveILetI false in
private theorem original_end_chart_inverse_derivative
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk) :
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    let cyl := UnitS3 × Completion.PositiveTime;
    ∀ (e : Bool) (endChart : OpenPartialHomeomorph P cyl),
      (∀ (p : cyl) (hoff : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk)),
        endChart.symm p = ASDGeometry.endPoint G e p hoff) →
      ∀ (p : cyl), p ∈ endChart.target →
      ∀ (hoff : ASDGeometry.openEndMap (d := disk) e p ∉ range (Completion.surfaceMap disk))
        (v : Model 3 × ℝ),
        mfderiv Completion.ambientEndModel (𝓡 4) endChart.symm p v =
          ASDGeometry.endVector G e p hoff v := by
  intro P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro cyl e endChart hEinv p hp hoff v
  obtain ⟨W,F,hW,hpW,hF,hFs,hFD⟩ := original_actual_end_has_same_complement_smooth_local_map G e p hoff
  have hm : endChart.symm =ᶠ[𝓝 p] F := by
    filter_upwards [(endChart.open_target.inter hW).mem_nhds ⟨hp,hpW⟩] with y hy
    have hoj : ASDGeometry.openEndMap (d := disk) e y ∉ range (Completion.surfaceMap disk) := by
      rw [← hF y hy.2]
      exact (F y).property
    exact (hEinv y hoj).trans (Subtype.ext (hF y hy.2).symm)
  exact (DFunLike.congr_fun (hm.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓡 4)) v).trans (hFD v)

run_cmd recordBoundary "ORIGINAL_END_INVERSE_DERIVATIVE_CHECKED"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
theorem the_actual_end_slice_has_its_literal_forward_and_inverse_product_chart_reads :
∀ {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z =>
    ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk);
  let EC := R3 × ℝ;
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ p, p ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
    ∀ (z₀ : Circle) (tm : Completion.PositiveTime), 1 < tm.val →
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := Complement Kb;
    ∀ (hp : ∀ y : B, off e (y.val,tm)) (y : B),
    let q := fun b : B => ASDGeometry.endPoint G e (b.val,tm) (hp b);
    let sp : OpenPartialHomeomorph UnitS3 R3 := {
        toFun := rotatedChartInverse (Kb z₀)
        invFun := rotatedChart (Kb z₀)
        source := complementOpen Kb
        target := complementCoordinateOpen Kb z₀
        map_source' y hy := complementCoordinates_mem Kb z₀ ⟨y,hy⟩
        map_target' _ hx := hx
        left_inv' b hb := rotatedChart_right_inv (Kb z₀) b (complementPoint_ne_pole Kb z₀ ⟨b,hb⟩)
        right_inv' x _ := rotatedChart_left_inv (Kb z₀) x
        open_source := (complementOpen Kb).isOpen
        open_target := (complementCoordinateOpen Kb z₀).isOpen
        continuousOn_toFun b hb :=
          (rotatedChartInverse_contMDiffAt (Kb z₀) b (complementPoint_ne_pole Kb z₀ ⟨b,hb⟩)).continuousAt.continuousWithinAt
        continuousOn_invFun := (rotatedChart_contMDiff (Kb z₀)).continuous.continuousOn
    };
    let tc := Completion.positiveTimeOpen.openPartialHomeomorphSubtypeCoe ⟨tm⟩;
    let productChart := sp.prod tc;
    let productTangent (r v : EC) : Model 3 × ℝ :=
      (mfderiv 𝓘(ℝ,R3) (𝓡 3) sp.symm r.1 v.1, v.2);
    ∃ endChart : OpenPartialHomeomorph P cyl,
      endChart.source = U ∧ q y ∈ endChart.source ∧
      let A := endChart.trans productChart;
      ContMDiffOn (𝓡 4) 𝓘(ℝ,EC) ∞ A A.source ∧
      ContMDiffOn 𝓘(ℝ,EC) (𝓡 4) ∞ A.symm A.target ∧
      (∀ b : B, q b ∈ A.source ∧ A (q b) = (complementCoordinates Kb z₀ b,tm.val)) ∧
      ∃ hDom : ∀ r : EC, r ∈ A.target →
          1 < (productChart.symm r).2.val ∧ off e (productChart.symm r),
        (∀ (r : EC) (hr : r ∈ A.target),
          A.symm r = ASDGeometry.endPoint G e (productChart.symm r) (hDom r hr).2) ∧
        (∀ (r : EC) (hr : r ∈ A.target) (v : EC),
          mfderiv 𝓘(ℝ,EC) (𝓡 4) A.symm r v =
            ASDGeometry.endVector G e (productChart.symm r) (hDom r hr).2 (productTangent r v))
:= by
  intro K disk G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro cyl off EC e U hU hRegion z₀ tm ht Kb B hp y q sp tc productChart productTangent
  let slice := q
  let z : cyl := (y.val,tm)
  let hz : off e z := hp y
  let htz : 1 < z.2.val := ht
  let centre := slice y
  obtain ⟨endChart,hEsource,hEtarget,hEread,hEinv,hE,hE'⟩ :=
    original_actual_end_region_has_smooth_partial_coordinates G e U hU hRegion z hz
  have hqE : centre ∈ endChart.source := by
    rw [hEsource]
    exact (hRegion centre).mpr ⟨z,hz,htz,rfl⟩
  refine ⟨endChart,hEsource,hqE,?_⟩
  intro A
  have hsp : ContMDiffOn (𝓡 3) 𝓘(ℝ,R3) ∞ sp sp.source := by
    intro b hb
    exact (rotatedChartInverse_contMDiffAt (Kb z₀) b
      (complementPoint_ne_pole Kb z₀ ⟨b,hb⟩)).contMDiffWithinAt
  have hsp' : ContMDiffOn 𝓘(ℝ,R3) (𝓡 3) ∞ sp.symm sp.target :=
    (rotatedChart_contMDiff (Kb z₀)).contMDiffOn
  have htm : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ tc tc.source :=
    (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)).contMDiffOn
  have htmId (r : ℝ) (hr : r ∈ tc.target) :
      (Subtype.val ∘ tc.symm : ℝ → ℝ) =ᶠ[𝓝 r] id := by
    have hn : ∀ᶠ s in 𝓝 r, s ∈ tc.target := tc.open_target.mem_nhds hr
    exact hn.mono fun _ hs => tc.right_inv hs
  have htm'At (r : ℝ) (hr : r ∈ tc.target) : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ tc.symm r :=
    (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen tc.symm r).mp
      (contMDiffAt_id.congr_of_eventuallyEq (htmId r hr))
  have htm' : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ tc.symm tc.target :=
    fun r hr => (htm'At r hr).contMDiffWithinAt
  have htmD (r : ℝ) (hr : r ∈ tc.target) :
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) tc.symm r = ContinuousLinearMap.id ℝ ℝ := by
    have hinc := original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen (tc.symm r)
    have hd := (htmId r hr).mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℝ))
    rw [mfderiv_comp r hinc.mdifferentiableAt ((htm'At r hr).mdifferentiableAt (by simp)),
      hinc.mfderiv, mfderiv_id] at hd
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hd v
  have hC : ContMDiffOn Completion.ambientEndModel 𝓘(ℝ,EC) ∞ productChart productChart.source := by
    rw [show 𝓘(ℝ,EC) = 𝓘(ℝ,R3).prod 𝓘(ℝ,ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hsp.prodMap htm
  have hC' : ContMDiffOn 𝓘(ℝ,EC) Completion.ambientEndModel ∞ productChart.symm productChart.target := by
    rw [show 𝓘(ℝ,EC) = 𝓘(ℝ,R3).prod 𝓘(ℝ,ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hsp'.prodMap htm'
  have hA : ContMDiffOn (𝓡 4) 𝓘(ℝ,EC) ∞ A A.source :=
    (hC.comp (hE.mono (fun _ hp => hp.1)) (fun _ hp => hp.2))
  have hAi : ContMDiffOn 𝓘(ℝ,EC) (𝓡 4) ∞ A.symm A.target :=
    (hE'.comp (hC'.mono (fun _ hp => hp.1)) (fun _ hp => hp.2))
  have hLiftD (y : EC) (hy : y ∈ A.target) (v : EC) :
      mfderiv 𝓘(ℝ,EC) Completion.ambientEndModel productChart.symm y v = productTangent y v := by
    have h₁ := ((hsp' y.1 hy.1.1).contMDiffAt (sp.open_target.mem_nhds hy.1.1)).mdifferentiableAt (by simp)
    have h₂ := (htm'At y.2 hy.1.2).mdifferentiableAt (by simp)
    rw [show 𝓘(ℝ,EC) = 𝓘(ℝ,R3).prod 𝓘(ℝ,ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    have hr := DFunLike.congr_fun (mfderiv_prodMap h₁ h₂) v
    refine hr.trans ?_
    have ht := DFunLike.congr_fun (htmD y.2 hy.1.2) v.2
    exact Prod.ext rfl ht
  have hDom (y : EC) (hy : y ∈ A.target) :
      1 < (productChart.symm y).2.val ∧
        ASDGeometry.openEndMap (d := disk) e (productChart.symm y) ∉ range (Completion.surfaceMap disk) := by
    have hh : productChart.symm y ∈ endChart.target := hy.2
    rw [hEtarget] at hh
    exact hh
  have hSymmRead (y : EC) (hy : y ∈ A.target) : A.symm y =
      ASDGeometry.endPoint G e (productChart.symm y) (hDom y hy).2 :=
    hEinv _ (hDom y hy).2
  have hAinvVal (y : EC) (hy : y ∈ A.target) (v : EC) :
      mfderiv 𝓘(ℝ,EC) (𝓡 4) A.symm y v =
      ASDGeometry.endVector G e (productChart.symm y) (hDom y hy).2 (productTangent y v) := by
    have h₁ := ((hE' (productChart.symm y) hy.2).contMDiffAt (endChart.open_target.mem_nhds hy.2)).mdifferentiableAt (by simp)
    have h₂ := ((hC' y hy.1).contMDiffAt (productChart.open_target.mem_nhds hy.1)).mdifferentiableAt (by simp)
    have hc := DFunLike.congr_fun (mfderiv_comp y h₁ h₂) v
    change mfderiv 𝓘(ℝ,EC) (𝓡 4) A.symm y v = _ at hc
    refine hc.trans ?_
    change mfderiv Completion.ambientEndModel (𝓡 4) endChart.symm (productChart.symm y)
      (mfderiv 𝓘(ℝ,EC) Completion.ambientEndModel productChart.symm y v) = _
    rw [hLiftD y hy v]
    exact original_end_chart_inverse_derivative G e endChart hEinv
      (productChart.symm y) hy.2 (hDom y hy).2 (productTangent y v)
  let coordinate (b : B) : EC := (complementCoordinates Kb z₀ b,tm.val)
  have hReadQ (b : B) : slice b ∈ A.source ∧ A (slice b) = coordinate b := by
    have hc : slice b ∈ endChart.source := by
      rw [hEsource]
      exact (hRegion (slice b)).mpr ⟨(b.val,tm),hp b,ht,rfl⟩
    have hv : endChart (slice b) = (b.val,tm) := hEread (b.val,tm) (hp b)
    refine ⟨⟨hc,?_⟩,?_⟩
    · change endChart (slice b) ∈ productChart.source
      rw [hv]
      exact ⟨b.property,mem_univ _⟩
    · change productChart (endChart (slice b)) = _
      rw [hv]
      rfl
  exact ⟨hA,hAi,hReadQ,hDom,hSymmRead,hAinvVal⟩
run_cmd recordBoundary "ACTUAL_PRODUCT_CHART_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndHasItsPureSpatialTimeProductChart
