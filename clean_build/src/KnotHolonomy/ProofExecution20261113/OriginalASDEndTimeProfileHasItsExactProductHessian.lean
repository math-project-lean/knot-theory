import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientTensorTimeTransport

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1009:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_739f29cba0c4_B1009_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient

private abbrev EndCoordinates := Model 3 × ℝ

section ProductCoordinateCalculus
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]

private theorem coordinate_inverse_differentials
    (e : OpenPartialHomeomorph M EndCoordinates)
    (he : ContMDiffOn (𝓡 4) 𝓘(ℝ,EndCoordinates) ∞ e e.source)
    (hi : ContMDiffOn 𝓘(ℝ,EndCoordinates) (𝓡 4) ∞ e.symm e.target)
    (p : M) (hp : p ∈ e.source) :
    let A := mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) e p;
    let B := mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) e.symm (e p);
    A ∘L B = ContinuousLinearMap.id ℝ EndCoordinates ∧
    B ∘L A = ContinuousLinearMap.id ℝ (Model 4) := by
  have hx := e.map_source hp
  have hA := ((he p hp).contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hB := ((hi (e p) hx).contMDiffAt (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hL : (e.symm ∘ e : M → M) =ᶠ[𝓝 p] id := by
    have hn : ∀ᶠ y in 𝓝 p, y ∈ e.source := e.open_source.mem_nhds hp
    exact hn.mono fun _ hy => e.left_inv hy
  have hR : (e ∘ e.symm : EndCoordinates → EndCoordinates) =ᶠ[𝓝 (e p)] id := by
    have hn : ∀ᶠ y in 𝓝 (e p), y ∈ e.target := e.open_target.mem_nhds hx
    exact hn.mono fun _ hy => e.right_inv hy
  have hleft := hL.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [mfderiv_comp p hB hA, mfderiv_id] at hleft
  have hright := hR.mfderiv_eq (I := 𝓘(ℝ,EndCoordinates)) (I' := 𝓘(ℝ,EndCoordinates))
  have hA' : MDifferentiableAt (𝓡 4) 𝓘(ℝ,EndCoordinates) e (e.symm (e p)) := by
    rw [e.left_inv hp]
    exact hA
  rw [mfderiv_comp (e p) hA' hB, e.left_inv hp, mfderiv_id] at hright
  exact ⟨hright, hleft⟩

private theorem smooth_constant_coordinate_section (v : EndCoordinates) :
    ContMDiff 𝓘(ℝ,EndCoordinates) 𝓘(ℝ,EndCoordinates).tangent ∞
      (fun x => (⟨x,v⟩ : TangentBundle 𝓘(ℝ,EndCoordinates) EndCoordinates)) := by
  have hp : ContMDiff 𝓘(ℝ,EndCoordinates) 𝓘(ℝ,EndCoordinates × EndCoordinates) ∞
      (fun x : EndCoordinates => (x,v)) := (contDiff_id.prodMk contDiff_const).contMDiff
  have h : ContMDiff (𝓘(ℝ,EndCoordinates).prod 𝓘(ℝ,EndCoordinates))
      𝓘(ℝ,EndCoordinates).tangent ∞
      (fun y : ModelProd EndCoordinates EndCoordinates =>
        (⟨y.1,y.2⟩ : TangentBundle 𝓘(ℝ,EndCoordinates) EndCoordinates)) :=
    (tangentBundleModelSpaceDiffeomorph (I := 𝓘(ℝ,EndCoordinates)) (⊤ : ℕ∞)).symm.contMDiff
  rw [← modelWithCornersSelf_prod] at h
  exact h.comp hp

private theorem pullback_constant_coordinates_commute [IsManifold (𝓡 4) ∞ M]
    (e : M → EndCoordinates) (p : M)
    (he : ContMDiffAt (𝓡 4) 𝓘(ℝ,EndCoordinates) ∞ e p) (v w : EndCoordinates) :
    _root_.VectorField.mlieBracket (𝓡 4)
      (_root_.VectorField.mpullback (𝓡 4) 𝓘(ℝ,EndCoordinates) e (fun _ => v))
      (_root_.VectorField.mpullback (𝓡 4) 𝓘(ℝ,EndCoordinates) e (fun _ => w)) p = 0 := by
  have hBracket : _root_.VectorField.mlieBracket 𝓘(ℝ,EndCoordinates)
      (fun _ : EndCoordinates => v) (fun _ : EndCoordinates => w) = 0 := by
    rw [← _root_.VectorField.mlieBracketWithin_univ, _root_.VectorField.mlieBracketWithin_eq_lieBracketWithin]
    funext x
    simp [_root_.VectorField.lieBracket]
  let : IsManifold (𝓡 4) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [← _root_.VectorField.mpullback_mlieBracket
    ((smooth_constant_coordinate_section v) (e p) |>.mdifferentiableAt (by simp))
    ((smooth_constant_coordinate_section w) (e p) |>.mdifferentiableAt (by simp)) he (by simp),
    hBracket]
  simp [_root_.VectorField.mpullback]

private theorem scalar_germ_mvfderiv (p : M) {f h : M → ℝ} (he : f =ᶠ[𝓝 p] h) :
    mvfderiv (𝓡 4) f p = mvfderiv (𝓡 4) h p := by
  ext v
  exact DFunLike.congr_fun (he.mfderiv_eq (I := 𝓡 4) (I' := 𝓘(ℝ,ℝ))) v

private theorem time_profile_native_derivative (e : M → EndCoordinates) (p : M) (F : M → ℝ)
    (η : ℝ → ℝ) (he : MDifferentiableAt (𝓡 4) 𝓘(ℝ,EndCoordinates) e p)
    (hη : DifferentiableAt ℝ η (e p).2) (hF : F =ᶠ[𝓝 p] fun q => η (e q).2)
    (v : TangentSpace (𝓡 4) p) :
    mvfderiv (𝓡 4) F p v = deriv η (e p).2 * (mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) e p v).2 := by
  rw [scalar_germ_mvfderiv p hF]
  let snd : EndCoordinates →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Model 3) ℝ
  have hD := (hη.hasDerivAt.hasFDerivAt.comp (e p) snd.hasFDerivAt)
  have hcomp := mvfderiv_comp_apply p hD.differentiableAt.mdifferentiableAt he v
  change mvfderiv (𝓡 4) ((η ∘ Prod.snd) ∘ e) p v = _
  refine hcomp.trans ?_
  rw [mvfderiv_eq_fderiv, hD.fderiv]
  change (mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) e p v).2 * deriv η (e p).2 = _
  exact mul_comm _ _

private theorem metric_time_direction_derivative_zero
    (ψ : EndCoordinates → M) (x : EndCoordinates) (m : M → ℝ)
    (hψ : MDifferentiableAt 𝓘(ℝ,EndCoordinates) (𝓡 4) ψ x)
    (hline : (fun t : ℝ => m (ψ (x.1,x.2+t))) =ᶠ[𝓝 0] fun _ => m (ψ x)) :
    mvfderiv (𝓡 4) m (ψ x) (mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) ψ x (0,1)) = 0 := by
  by_cases hd : MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) m (ψ x)
  · rw [← mvfderiv_comp_apply x hd hψ, mvfderiv_eq_fderiv]
    let line (t : ℝ) : EndCoordinates := (x.1,x.2+t)
    have hL : HasDerivAt line (0,1) 0 :=
      (hasDerivAt_const 0 x.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add x.2)
    have hL0 : line 0 = x := by simp [line]
    have hCm : HasFDerivAt (m ∘ ψ) (fderiv ℝ (m ∘ ψ) x) (line 0) := by
      rw [hL0]
      exact (hd.comp x hψ).differentiableAt.hasFDerivAt
    have hD := (hCm.comp 0 hL.hasFDerivAt).hasDerivAt
    have hEq : deriv (fun t : ℝ => m (ψ (x.1,x.2+t))) 0 = fderiv ℝ (m ∘ ψ) x (0,1) := by
      simpa [line,Function.comp_def,ContinuousLinearMap.comp_apply] using hD.deriv
    have hZero := hline.deriv_eq
    rw [deriv_const] at hZero
    exact hEq.symm.trans hZero
  · have hz := mfderiv_zero_of_not_mdifferentiableAt hd
    rw [mvfderiv, hz]
    simp

end ProductCoordinateCalculus

run_cmd recordBoundary "COORDINATE_CALCULUS_DECLS_DONE"

private theorem same_spatial_end_metric {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (D : ASDGeometry.MetricData G) (ν : ℕ)
    (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ e (z z' : UnitS3 × Completion.PositiveTime)
      (_h : z.1 = z'.1) (_ht : 1 < z.2.val) (_ht' : 1 < z'.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk))
      (hz' : ASDGeometry.openEndMap (d := disk) e z' ∉ range (Completion.surfaceMap disk))
      (v w : EndCoordinates),
      D.metric.tensor (ASDGeometry.endPoint G e z hz)
        (ASDGeometry.endVector G e z hz v) (ASDGeometry.endVector G e z hz w) =
      D.metric.tensor (ASDGeometry.endPoint G e z' hz')
        (ASDGeometry.endVector G e z' hz' v) (ASDGeometry.endVector G e z' hz' w) := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro e z z' h ht ht' hz hz' v w
  have hb : ASDGeometry.endBoundaryPoint G e z hz = ASDGeometry.endBoundaryPoint G e z' hz' := Subtype.ext h
  have hs (x : EndCoordinates) : ASDGeometry.endSpatialVector G e z hz x =
      ASDGeometry.endSpatialVector G e z' hz' x := by
    unfold ASDGeometry.endSpatialVector
    rw [hb]
  rw [hD.2.2 e z ht hz v w, hD.2.2 e z' ht' hz' v w, hb, hs v, hs w]

private theorem end_vector_pair_with_time {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (D : ASDGeometry.MetricData G) (ν : ℕ)
    (hD : ASDGeometry.MetricConditions G ν D) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ e (z : UnitS3 × Completion.PositiveTime) (_ht : 1 < z.2.val)
      (hz : ASDGeometry.openEndMap (d := disk) e z ∉ range (Completion.surfaceMap disk))
      (v : EndCoordinates),
      D.metric.tensor (ASDGeometry.endPoint G e z hz)
        (ASDGeometry.endVector G e z hz v) (ASDGeometry.endVector G e z hz (0,1)) = v.2 := by
  let := G.ambientCharts
  let := G.ambientManifold
  intro e z ht hz v
  have h0 : ASDGeometry.endSpatialVector G e z hz (0,1) = 0 := by
    unfold ASDGeometry.endSpatialVector
    exact map_zero _
  have hν : (ν : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD.1
  let b := BoundaryConeMetric.metric (ASDGeometry.endKnot (K := K) e) (ν : ℝ) hν
  have h := hD.2.2 e z ht hz v (0,1)
  change _ = v.2 * 1 + b.tensor (ASDGeometry.endBoundaryPoint G e z hz)
    (ASDGeometry.endSpatialVector G e z hz v) (ASDGeometry.endSpatialVector G e z hz (0,1)) at h
  rw [h0, map_zero, mul_one, add_zero] at h
  exact h

run_cmd recordBoundary "ACTUAL_PRODUCT_METRIC_DECLS_DONE"

theorem actual_end_time_profile_has_its_native_product_hessian_and_negative_trace :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let cyl := UnitS3 × Completion.PositiveTime;
  let off := fun e z => ASDGeometry.openEndMap (d := disk) e z ∉
    Set.range (Completion.surfaceMap disk);
  let g := S.metricData.metric;
  S.GeometryConditions →
  ∀ (e : Bool) (U : Set P), IsOpen U →
    (∀ q, q ∈ U ↔ ∃ (z : cyl) (hz : off e z),
      1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = q) →
  ∀ (f : P → ℝ) (hf : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ f) (η : ℝ → ℝ),
    ContDiff ℝ ∞ η →
    (∀ (z : cyl) (hz : off e z), 1 < z.2.val →
      f (ASDGeometry.endPoint G e z hz) = η z.2.val) →
  ∀ (z : cyl) (hz : off e z), 1 < z.2.val →
    let q := ASDGeometry.endPoint G e z hz;
    (∀ v w : TangentSpace Completion.ambientEndModel z,
      OriginalASDDataToCoulombQuotient.originalRealScalarJet g f hf 2 q
        ![ASDGeometry.endVector G e z hz v,ASDGeometry.endVector G e z hz w] =
        deriv (deriv η) z.2.val * v.2 * w.2) ∧
    OriginalASDDataToCoulombQuotient.originalRealScalarLaplacian g f hf q =
      -deriv (deriv η) z.2.val := by
  intro K disk ν omega S G P
  let := G.ambientCharts
  let := G.ambientManifold
  intro cyl off g hGeom e U hU hRegion f hf η hη hValues z hz htz q
  obtain ⟨E,hEsource,hEtarget,hEread,hEinv,hE,hE'⟩ :=
    original_actual_end_region_has_smooth_partial_coordinates G e U hU hRegion z hz
  have hqE : q ∈ E.source := by
    rw [hEsource]
    exact (hRegion q).mpr ⟨z,hz,htz,rfl⟩
  let sp := chartAt (Model 3) z.1
  let tm := Completion.positiveTimeOpen.openPartialHomeomorphSubtypeCoe ⟨z.2⟩
  let C := sp.prod tm
  let A := E.trans C
  have hsp : ContMDiffOn (𝓡 3) (𝓡 3) ∞ sp sp.source := by
    exact contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞) (x := z.1)
  have hsp' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ sp.symm sp.target := by
    simpa [sp, extChartAt_target, extChartAt_coe_symm, Function.comp_def] using
      (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) z.1)
  have htm : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ tm tm.source :=
    (contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (U := Completion.positiveTimeOpen)).contMDiffOn
  have htmId (r : ℝ) (hr : r ∈ tm.target) :
      (Subtype.val ∘ tm.symm : ℝ → ℝ) =ᶠ[𝓝 r] id := by
    have hn : ∀ᶠ s in 𝓝 r, s ∈ tm.target := tm.open_target.mem_nhds hr
    exact hn.mono fun _ hs => tm.right_inv hs
  have htm'At (r : ℝ) (hr : r ∈ tm.target) : ContMDiffAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ tm.symm r :=
    (ContMDiffAt.subtypeVal_comp_iff Completion.positiveTimeOpen tm.symm r).mp
      (contMDiffAt_id.congr_of_eventuallyEq (htmId r hr))
  have htm' : ContMDiffOn 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ tm.symm tm.target :=
    fun r hr => (htm'At r hr).contMDiffWithinAt
  have htmD (r : ℝ) (hr : r ∈ tm.target) :
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) tm.symm r = ContinuousLinearMap.id ℝ ℝ := by
    have hinc := original_open_real_inclusion_has_native_derivative Completion.positiveTimeOpen (tm.symm r)
    have hd := (htmId r hr).mfderiv_eq (I := 𝓘(ℝ,ℝ)) (I' := 𝓘(ℝ,ℝ))
    rw [mfderiv_comp r hinc.mdifferentiableAt ((htm'At r hr).mdifferentiableAt (by simp)),
      hinc.mfderiv, mfderiv_id] at hd
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hd v
  have hC : ContMDiffOn Completion.ambientEndModel 𝓘(ℝ,EndCoordinates) ∞ C C.source := by
    rw [show 𝓘(ℝ,EndCoordinates) = (𝓡 3).prod 𝓘(ℝ,ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hsp.prodMap htm
  have hC' : ContMDiffOn 𝓘(ℝ,EndCoordinates) Completion.ambientEndModel ∞ C.symm C.target := by
    rw [show 𝓘(ℝ,EndCoordinates) = (𝓡 3).prod 𝓘(ℝ,ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    exact hsp'.prodMap htm'
  have hA : ContMDiffOn (𝓡 4) 𝓘(ℝ,EndCoordinates) ∞ A A.source :=
    (hC.comp (hE.mono (fun _ hp => hp.1)) (fun _ hp => hp.2))
  have hAi : ContMDiffOn 𝓘(ℝ,EndCoordinates) (𝓡 4) ∞ A.symm A.target :=
    (hE'.comp (hC'.mono (fun _ hp => hp.1)) (fun _ hp => hp.2))
  have hqA : q ∈ A.source := ⟨hqE, by
    change E q ∈ C.source
    rw [hEread z hz]
    exact ⟨mem_chart_source _ _, mem_univ _⟩⟩
  let x := A q
  have hxA : x ∈ A.target := A.map_source hqA
  have hxq : A.symm x = q := A.left_inv hqA
  have hxEnd : C.symm x = z := by
    have h := C.left_inv hqA.2
    change C.symm x = E q at h
    exact h.trans (hEread z hz)
  have timeCoordinate (y : EndCoordinates) (hy : y ∈ A.target) :
      (C.symm y).2.val = y.2 := tm.right_inv hy.1.2
  let lift (y v : EndCoordinates) : EndCoordinates :=
    (mfderiv (𝓡 3) (𝓡 3) sp.symm y.1 v.1, v.2)
  have hLiftD (y : EndCoordinates) (hy : y ∈ A.target) (v : EndCoordinates) :
      mfderiv 𝓘(ℝ,EndCoordinates) Completion.ambientEndModel C.symm y v = lift y v := by
    have h₁ := ((hsp' y.1 hy.1.1).contMDiffAt (sp.open_target.mem_nhds hy.1.1)).mdifferentiableAt (by simp)
    have h₂ := (htm'At y.2 hy.1.2).mdifferentiableAt (by simp)
    rw [show 𝓘(ℝ,EndCoordinates) = (𝓡 3).prod 𝓘(ℝ,ℝ) from modelWithCornersSelf_prod,
      ← chartedSpaceSelf_prod]
    have hr := DFunLike.congr_fun (mfderiv_prodMap h₁ h₂) v
    refine hr.trans ?_
    have ht := DFunLike.congr_fun (htmD y.2 hy.1.2) v.2
    exact Prod.ext rfl ht
  have hDom (y : EndCoordinates) (hy : y ∈ A.target) :
      1 < (C.symm y).2.val ∧ off e (C.symm y) := by
    have hh : C.symm y ∈ E.target := hy.2
    rw [hEtarget] at hh
    exact hh
  have endInvD (p : cyl) (hp : p ∈ E.target) (hoff : off e p) (v : EndCoordinates) :
      mfderiv Completion.ambientEndModel (𝓡 4) E.symm p v =
        ASDGeometry.endVector G e p hoff v := by
    obtain ⟨W,F,hW,hpW,hF,hFs,hFD⟩ := original_actual_end_has_same_complement_smooth_local_map G e p hoff
    have hm : E.symm =ᶠ[𝓝 p] F := by
      filter_upwards [(E.open_target.inter hW).mem_nhds ⟨hp,hpW⟩] with y hy
      have hoj : off e y := by
        change ASDGeometry.openEndMap e y ∉ range (Completion.surfaceMap disk)
        rw [← hF y hy.2]
        exact (F y).property
      exact (hEinv y hoj).trans (Subtype.ext (hF y hy.2).symm)
    exact (DFunLike.congr_fun (hm.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓡 4)) v).trans (hFD v)
  have hSymmRead (y : EndCoordinates) (hy : y ∈ A.target) : A.symm y =
      ASDGeometry.endPoint G e (C.symm y) (hDom y hy).2 :=
    hEinv _ (hDom y hy).2
  have hAinvVal (y : EndCoordinates) (hy : y ∈ A.target) (v : EndCoordinates) :
      mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) A.symm y v =
      ASDGeometry.endVector G e (C.symm y) (hDom y hy).2 (lift y v) := by
    have h₁ := ((hE' (C.symm y) hy.2).contMDiffAt (E.open_target.mem_nhds hy.2)).mdifferentiableAt (by simp)
    have h₂ := ((hC' y hy.1).contMDiffAt (C.open_target.mem_nhds hy.1)).mdifferentiableAt (by simp)
    have hc := DFunLike.congr_fun (mfderiv_comp y h₁ h₂) v
    change mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) A.symm y v = _ at hc
    refine hc.trans ?_
    change mfderiv Completion.ambientEndModel (𝓡 4) E.symm (C.symm y)
      (mfderiv 𝓘(ℝ,EndCoordinates) Completion.ambientEndModel C.symm y v) = _
    rw [hLiftD y hy v]
    exact endInvD (C.symm y) hy.2 (hDom y hy).2 (lift y v)
  let X (v : EndCoordinates) := _root_.VectorField.mpullback (𝓡 4) 𝓘(ℝ,EndCoordinates) A (fun _ => v)
  have hXInv (p : P) (hp : p ∈ A.source) (v : EndCoordinates) :
      X v p = (mfderiv 𝓘(ℝ,EndCoordinates) (𝓡 4) A.symm (A p)) v := by
    have h := coordinate_inverse_differentials A hA hAi p hp
    change ((mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) A p).inverse) v = _
    rw [ContinuousLinearMap.inverse_eq h.1 h.2]
    rfl
  have hXD (p : P) (hp : p ∈ A.source) (v : EndCoordinates) :
      mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) A p (X v p) = v := by
    rw [hXInv p hp v]
    exact DFunLike.congr_fun (coordinate_inverse_differentials A hA hAi p hp).1 v
  have hXS (v : EndCoordinates) : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p,X v p⟩ : TangentBundle (𝓡 4) P)) A.source := by
    intro p hp
    have h := coordinate_inverse_differentials A hA hAi p hp
    have hi := ContinuousLinearMap.IsInvertible.of_inverse h.1 h.2
    exact (((smooth_constant_coordinate_section v) (A p)).mpullback_vectorField_preimage
      ((hA p hp).contMDiffAt (A.open_source.mem_nhds hp)) hi (by simp)).contMDiffWithinAt
  let T := X (0,1)
  have hXP (y : EndCoordinates) (hy : y ∈ A.target) (v : EndCoordinates) :
      X v (A.symm y) =
        ASDGeometry.endVector G e (C.symm y) (hDom y hy).2 (lift y v) := by
    rw [hXInv _ (A.map_target hy), A.right_inv hy]
    exact hAinvVal y hy v
  have hLiftTime (y : EndCoordinates) : lift y (0,1) = (0,1) := by
    simp [lift]
  have hPair (p : P) (hp : p ∈ A.source) (v : EndCoordinates) : g.tensor p (X v p) (T p) = v.2 := by
    let y := A p
    have hy := A.map_source hp
    have hpy : A.symm y = p := A.left_inv hp
    have h := end_vector_pair_with_time G S.metricData ν hGeom.metric e (C.symm y)
      (hDom y hy).1 (hDom y hy).2 (lift y v)
    have h1 := hXP y hy v
    have h2 := hXP y hy (0,1)
    rw [hLiftTime] at h2
    have hh : g.tensor (A.symm y) (X v (A.symm y)) (T (A.symm y)) = v.2 := by
      change _ = (lift y v).2
      rw [hSymmRead y hy]
      -- Restore the transported vector values after the dependent base point is rewritten.
      have h1' := h1
      have h2' := h2
      rw [hSymmRead y hy] at h1' h2'
      change g.tensor _ (X v _) (X (0,1) _) = _
      rw [h1', h2']
      exact h
    rw [hpy] at hh
    exact hh
  have hCovConst (v w : EndCoordinates) :
      mvfderiv (𝓡 4) (fun p => g.tensor p (X v p) (X w p)) q (T q) = 0 := by
    have hm : (fun t : ℝ => (x.1,x.2+t) : ℝ → EndCoordinates) ⁻¹' A.target ∈ 𝓝 (0 : ℝ) := by
      have hh : Continuous (fun t : ℝ => (x.1,x.2+t)) := continuous_const.prodMk (continuous_const.add continuous_id)
      exact (A.open_target.preimage hh).mem_nhds (by simpa using hxA)
    have heq : (fun t : ℝ => g.tensor (A.symm (x.1,x.2+t))
        (X v (A.symm (x.1,x.2+t))) (X w (A.symm (x.1,x.2+t)))) =ᶠ[𝓝 0]
      fun _ => g.tensor (A.symm x) (X v (A.symm x)) (X w (A.symm x)) := by
      filter_upwards [hm] with t ht
      let y : EndCoordinates := (x.1,x.2+t)
      have hy : y ∈ A.target := ht
      change g.tensor (A.symm y) (X v (A.symm y)) (X w (A.symm y)) = _
      have hYv := hXP y hy v
      have hYw := hXP y hy w
      have hXv := hXP x hxA v
      have hXw := hXP x hxA w
      rw [hSymmRead y hy] at hYv hYw
      rw [hSymmRead x hxA] at hXv hXw
      rw [hSymmRead y hy, hSymmRead x hxA, hYv, hYw, hXv, hXw]
      exact same_spatial_end_metric G S.metricData ν hGeom.metric e (C.symm y) (C.symm x)
        rfl (hDom y hy).1 (hDom x hxA).1 (hDom y hy).2 (hDom x hxA).2 (lift x v) (lift x w)
    have hh := metric_time_direction_derivative_zero A.symm x
      (fun p => g.tensor p (X v p) (X w p))
      ((hAi x hxA).contMDiffAt (A.open_target.mem_nhds hxA) |>.mdifferentiableAt (by simp)) heq
    rw [hxq] at hh
    rw [show T q = _ from hXInv q hqA (0,1)]
    exact hh
  have hXC (v : EndCoordinates) := (
    (hXS v q hqA).contMDiffAt (A.open_source.mem_nhds hqA)).mdifferentiableAt (by simp)
  have hComm (v w : EndCoordinates) : _root_.VectorField.mlieBracket (𝓡 4) (X v) (X w) q = 0 :=
    pullback_constant_coordinates_commute A q ((hA q hqA).contMDiffAt (A.open_source.mem_nhds hqA)) v w
  have hConn (v w : EndCoordinates) : g.tensor q (CovariantSobolev.leviCivitaFormula g (X w) (X v) q) (T q) = 0 := by
    have h₁ : (fun p => g.tensor p (X w p) (T p)) =ᶠ[𝓝 q] fun _ => w.2 := by
      have hn : ∀ᶠ p in 𝓝 q, p ∈ A.source := A.open_source.mem_nhds hqA
      exact hn.mono fun p hp => hPair p hp w
    have h₂ : (fun p => g.tensor p (T p) (X v p)) =ᶠ[𝓝 q] fun _ => v.2 := by
      have hn : ∀ᶠ p in 𝓝 q, p ∈ A.source := A.open_source.mem_nhds hqA
      exact hn.mono fun p hp => (g.symmetric p _ _).trans (hPair p hp v)
    rw [KnotHolonomy.ProofExecution20261113.LeviCivitaKoszul.koszul g q (X v) (X w) T
      (hXC v) (hXC w) (hXC (0,1)), scalar_germ_mvfderiv q h₁, scalar_germ_mvfderiv q h₂,
      mvfderiv_const, mvfderiv_const, hCovConst v w,
      show _root_.VectorField.mlieBracket (𝓡 4) (X v) T q = 0 from hComm v (0,1),
      hComm w v, show _root_.VectorField.mlieBracket (𝓡 4) T (X w) q = 0 from hComm (0,1) w]
    simp
  have hηD : Differentiable ℝ η := hη.differentiable (by simp)
  have hηDD : Differentiable ℝ (deriv η) :=
    (hη.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) from by simp)).differentiable_deriv_two
  have hProfile (p : P) (hp : p ∈ A.source) : f p = η (A p).2 := by
    have hSource : p ∈ E.source := hp.1
    rw [hEsource] at hSource
    obtain ⟨p',hOff,hTime,rfl⟩ := (hRegion p).mp hSource
    change f (ASDGeometry.endPoint G e p' hOff) = η (tm (E (ASDGeometry.endPoint G e p' hOff)).2)
    rw [hEread p' hOff]
    exact hValues p' hOff hTime
  have hFirst (p : P) (hp : p ∈ A.source) (v : EndCoordinates) :
      mvfderiv (𝓡 4) f p (X v p) = deriv η (A p).2 * v.2 := by
    have hNear : f =ᶠ[𝓝 p] fun y => η (A y).2 := by
      have hn : ∀ᶠ y in 𝓝 p, y ∈ A.source := A.open_source.mem_nhds hp
      exact hn.mono hProfile
    have hc := time_profile_native_derivative A p f η
      ((hA p hp).contMDiffAt (A.open_source.mem_nhds hp) |>.mdifferentiableAt (by simp))
      (hηD _) hNear (X v p)
    rwa [hXD p hp v] at hc
  have hHess (v w : EndCoordinates) : originalRealScalarJet g f hf 2 q ![X v q,X w q] =
      deriv (deriv η) x.2 * v.2 * w.2 := by
    have hTail : (fun p => mvfderiv (𝓡 4) f p (X w p)) =ᶠ[𝓝 q]
        fun p => (deriv η (A p).2) * w.2 := by
      have hn : ∀ᶠ p in 𝓝 q, p ∈ A.source := A.open_source.mem_nhds hqA
      exact hn.mono fun p hp => hFirst p hp w
    have hd := time_profile_native_derivative A q (fun p => mvfderiv (𝓡 4) f p (X w p))
      (fun t => deriv η t * w.2) ((hA q hqA).contMDiffAt (A.open_source.mem_nhds hqA) |>.mdifferentiableAt (by simp))
      ((hηDD _).mul_const _) hTail (X v q)
    rw [hXD q hqA v, ((hηDD x.2).hasDerivAt.mul_const w.2).deriv] at hd
    have hc : mvfderiv (𝓡 4) f q (CovariantSobolev.leviCivitaFormula g (X w) (X v) q) = 0 := by
      let c := CovariantSobolev.leviCivitaFormula g (X w) (X v) q
      let d := mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) A q c
      have hD : X d q = c := by
        rw [hXInv q hqA d]
        exact DFunLike.congr_fun (coordinate_inverse_differentials A hA hAi q hqA).2 c
      have hTime : d.2 = 0 := by
        rw [← hPair q hqA d, hD]
        exact hConn v w
      change mvfderiv (𝓡 4) f q c = 0
      rw [← hD, hFirst q hqA d, hTime, mul_zero]
    rw [original_real_second_scalar_jet_eq_native_hessian_on g f hf A.source A.open_source
      (X v) (X w) (hXS v) (hXS w) q hqA, originalNativeScalarHessian, hd, hc]
    ring
  have hxTime : x.2 = z.2.val := by rw [← timeCoordinate x hxA, hxEnd]
  have hxPush (v : EndCoordinates) : X v q =
      ASDGeometry.endVector G e z hz (lift x v) := by
    have h := hXP x hxA v
    rw [hxq] at h
    have hh : ASDGeometry.endVector G e (C.symm x) (hDom x hxA).2 (lift x v) =
        ASDGeometry.endVector G e z hz (lift x v) := by
      have he : (⟨C.symm x, (hDom x hxA).2⟩ : {p : cyl // off e p}) = ⟨z, hz⟩ :=
        Subtype.ext hxEnd
      exact congrArg (fun z' : {p : cyl // off e p} =>
        (ASDGeometry.endVector G e z'.val z'.property (lift x v) : Model 4)) he
    exact h.trans hh
  let L := mfderiv (𝓡 4) 𝓘(ℝ,EndCoordinates) A q
  have hXL (v : TangentSpace (𝓡 4) q) : X (L v) q = v := by
    rw [hXInv q hqA]
    exact DFunLike.congr_fun (coordinate_inverse_differentials A hA hAi q hqA).2 v
  refine ⟨?_, ?_⟩
  · intro v w
    let v' := ASDGeometry.endVector G e z hz v
    let w' := ASDGeometry.endVector G e z hz w
    obtain ⟨E₀,hE₀⟩ := original_actual_endVector_is_continuous_linear_equivalence G e z hz
    have hTimeRead (u : EndCoordinates) : (L (ASDGeometry.endVector G e z hz u)).2 = u.2 := by
      have he := (hXL (ASDGeometry.endVector G e z hz u)).symm.trans (hxPush (L (ASDGeometry.endVector G e z hz u)))
      have hh := E₀.injective ((hE₀ u).trans (he.trans (hE₀ _).symm))
      exact (congrArg Prod.snd hh).symm
    have h := hHess (L v') (L w')
    rw [hXL v', hXL w', hxTime, hTimeRead v, hTimeRead w] at h
    exact h
  · let ONB := CFCMetricReadout.originalMetricONB g q
    let N := PhysicalTangentMetric.PhysicalTangent.toNative g q
    let t := N.symm (T q)
    have hUnit : ‖t‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change g.tensor q (N t) (N t) = 1
      rw [show N t = T q from N.apply_symm_apply _, show T q = X (0,1) q from rfl]
      exact hPair q hqA (0,1)
    have hRead (i : Fin 4) : (L (CovariantSobolev.metricFrame g q i)).2 = inner ℝ (ONB i) t := by
      have ho := congrFun (CFCMetricReadout.originalMetricONB_full_value g q) i
      change ONB i = N.symm (CovariantSobolev.metricFrame g q i) at ho
      rw [ho]
      change _ = g.tensor q (N (N.symm (CovariantSobolev.metricFrame g q i))) (N t)
      rw [N.apply_symm_apply, show N t = T q from N.apply_symm_apply _]
      have hp := hPair q hqA (L (CovariantSobolev.metricFrame g q i))
      rw [hXL (CovariantSobolev.metricFrame g q i)] at hp
      exact hp.symm
    have hS : ∑ i, (inner ℝ (ONB i) t)^2 = 1 := by
      simpa only [real_inner_comm t] using (ONB.sum_sq_inner_left t).trans hUnit
    unfold originalRealScalarLaplacian
    apply congrArg Neg.neg
    calc
      _ = ∑ i : Fin 4, deriv (deriv η) z.2.val * (inner ℝ (ONB i) t)^2 := by
        apply Finset.sum_congr rfl
        intro i _
        let m := CovariantSobolev.metricFrame g q i
        have hp := hHess (L m) (L m)
        rw [hXL m, hxTime, hRead i] at hp
        rw [hp, pow_two]
        ring
      _ = _ := by rw [← Finset.mul_sum, hS, mul_one]

run_cmd recordBoundary "ORIGINAL_PRODUCT_HESSIAN_AND_TRACE_DECL_DONE"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDEndTimeProfileHasItsExactProductHessian
