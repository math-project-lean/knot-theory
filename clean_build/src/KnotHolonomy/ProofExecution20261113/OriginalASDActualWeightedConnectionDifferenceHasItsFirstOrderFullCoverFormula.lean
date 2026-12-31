import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverTensorJets
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientNativeScalarSecondJet
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientScalarFirstOrder
import KnotHolonomy.ProofExecution20261113.OriginalASDScalarLaplacianPerturbationInActualCFCJets
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularWeightSuppliesItsSamePositiveAxisLiftAndExactEndDrift

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula

universe u

set_option backward.isDefEq.respectTransparency false
open private cover_gram_is_metric_gram trace_through_cover from KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

set_option linter.style.haveILetI false
private abbrev X4 := Model 4
private abbrev Ad := ASDAdjoint.AdjointModel
private abbrev EndAd := Ad →L[ℝ] Ad
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

private def axis (i : Fin 4) : X4 := EuclideanSpace.single i 1

private def recordBoundary (stage : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn ("AGY58:" ++ stage)
  out.flush

private theorem coordinate_sum (v : X4) : (∑ i, v.ofLp i • axis i) = v := by
  convert (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v using 1
  simp [axis, EuclideanSpace.basisFun_apply]

private theorem diff_at_on_open {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set X4} (hU : IsOpen U) {x : X4} (hx : x ∈ U)
    {f : X4 → F} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f x :=
  ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)


run_cmd recordBoundary "METRIC_TRACE_READY"

/-- Apply the weight product rule to the actual first-order Hessian difference. -/
private theorem weighted_difference_slot
    {w : X4 → ℝ} {θ : X4 → Ad} {x : X4} {di dj : X4}
    (dw : DifferentiableAt ℝ w x) (dθ : DifferentiableAt ℝ θ x) (hw : w x ≠ 0)
    (Bi Bj : EndAd) (ci : EndAd) (cj : X4 → EndAd)
    (dcj : DifferentiableAt ℝ cj x) (Γc : EndAd) :
    (w x)⁻¹ •
      (fderiv ℝ (fun y => cj y (w y • θ y)) x di +
        Bi (cj x (w x • θ x)) - Γc (w x • θ x) +
        ci (fderiv ℝ (fun y => w y • θ y) x dj + Bj (w x • θ x)) +
        ci (cj x (w x • θ x))) =
      let Ai := Bi + ((w x)⁻¹ * fderiv ℝ w x di) • ContinuousLinearMap.id ℝ Ad
      let Aj := Bj + ((w x)⁻¹ * fderiv ℝ w x dj) • ContinuousLinearMap.id ℝ Ad
      ci (fderiv ℝ θ x dj) + cj x (fderiv ℝ θ x di) +
        (fderiv ℝ cj x di + Ai.comp (cj x) + ci.comp Aj + ci.comp (cj x) - Γc) (θ x) := by
  have he : (fun y => cj y (w y • θ y)) = fun y => w y • cj y (θ y) :=
    funext fun y => map_smul (cj y) (w y) (θ y)
  rw [he, fderiv_fun_smul dw (dcj.clm_apply dθ), fderiv_clm_apply dcj dθ,
    fderiv_fun_smul dw dθ]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    sub_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, smul_add, smul_sub,
    smul_smul, inv_mul_cancel₀ hw, one_smul]
  abel

run_cmd recordBoundary "WEIGHTED_FIRST_ORDER_SLOT_READY"


/- Extend a constant cover direction to a smooth native vector field near a punctured point. -/
set_option linter.unusedVariables false in
private theorem constant_cover_field_germ
    {K : Representative} {disk : ImmersedDisk K} (G : Completion.Geometry disk)
    {ν : ℕ} (hν : ν ≠ 0) (C : ASDGeometry.AdaptedNormalChart G) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ∀ (e : OpenPartialHomeomorph X4 (ASDGeometry.Complement G)) (U : Set X4)
      (hU : IsOpen U) (ho : U ⊆ ASDAdjoint.OffAxisSource (G := G) ν C)
      (hs : U ⊆ e.source)
      (hr : ∀ (w : ASDAdjoint.OffAxisSource (G := G) ν C), w.val ∈ U →
        e w.val = ASDAdjoint.coverPoint ν C w)
      (he : ∀ w ∈ U, ContMDiffAt (𝓡 4) (𝓡 4) ∞ e w)
      (z : ASDAdjoint.OffAxisSource (G := G) ν C) (hz : z.val ∈ U) (v : X4),
      ∃ Y : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G),
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q, Y q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) ∧
        ∀ᶠ x in 𝓝 z.val,
          ∃ hx : x ∈ ASDAdjoint.OffAxisSource (G := G) ν C,
            Y (ASDAdjoint.coverPoint ν C ⟨x,hx⟩) = ASDAdjoint.coverTangent ν C ⟨x,hx⟩ v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  intro e U hU ho hs hr he z hz v
  let W := e '' U
  have hW : IsOpen W := e.isOpen_image_of_subset_source hU hs
  have hwq : ASDAdjoint.coverPoint ν C z ∈ W := ⟨z.val,hz,hr z hz⟩
  have hinv (x : X4) (hx : x ∈ U) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e.symm (e x) := by
    let w : ASDAdjoint.OffAxisSource (G := G) ν C := ⟨x,ho hx⟩
    obtain ⟨f,hfs,hfread,_,hfback⟩ :=
      original_complement_uniformizing_map_smooth_local_inverse G hν C w
    have hft : e x ∈ f.target := by
      rw [hr w hx, ← hfread w hfs]
      exact f.map_source hfs
    have hback : f.symm (e x) = x := by
      have hh : e x = f x := (hr w hx).trans (hfread w hfs).symm
      rw [hh, f.left_inv hfs]
    have hagree : (f.symm : ASDGeometry.Complement G → X4) =ᶠ[𝓝 (e x)] e.symm := by
      have hn : ∀ᶠ q in 𝓝 (e x), f.symm q ∈ U := by
        have hh := (f.symm.continuousAt hft).eventually (hU.mem_nhds (show f.symm (e x) ∈ U by rwa [hback]))
        exact hh
      filter_upwards [hn, f.open_target.mem_nhds hft] with q hq hqt
      have hn' : f.symm q ∈ f.source := f.map_target hqt
      let y : ASDAdjoint.OffAxisSource (G := G) ν C := ⟨f.symm q, ho hq⟩
      have ha : e (f.symm q) = q := (hr y hq).trans ((hfread y hn').symm.trans (f.right_inv hqt))
      exact (congrArg (fun a : ASDGeometry.Complement G => e.symm a) ha).symm.trans (e.left_inv (hs hq)) |> Eq.symm
    exact (show ContMDiffAt (𝓡 4) (𝓡 4) ∞ f.symm (e x) by
      rw [hr w hx]
      exact hfback).congr_of_eventuallyEq hagree.symm
  let Z : CovariantSobolev.VectorField (n := 4) (M := X4) :=
    fun x => (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v
  have hZ : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x,Z x⟩ : TangentBundle (𝓡 4) X4)) := by
    intro x
    apply (contMDiffAt_section x).mpr
    simp only [trivializationAt_model_space_apply]
    change ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun _ : X4 => v) x
    exact
      (contMDiffAt_const (c := v) : ContMDiffAt (𝓡 4) 𝓘(ℝ,X4) ∞ (fun _ : X4 => v) x)
  let Y₀ := _root_.VectorField.mpullback (𝓡 4) (𝓡 4) e.symm Z
  have hsmooth : ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun q => (⟨q,Y₀ q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) W := by
    rintro q ⟨x,hx,rfl⟩
    have hrange := e.map_source (hs hx)
    have hback := hinv x hx
    have hfor : ContMDiffAt (𝓡 4) (𝓡 4) ∞ e (e.symm (e x)) := by rw [e.left_inv (hs hx)]; exact he x hx
    have hbi := original_smooth_local_coordinate_mfderiv_invertible e.symm (e x) hrange hback hfor
    exact ((hZ _).mpullback_vectorField_preimage hback hbi (by simp)).contMDiffWithinAt
  obtain ⟨Y,hY,hgerm⟩ := original_local_smooth_section_has_global_germ
    (F := X4) (V := TangentSpace (𝓡 4) (M := ASDGeometry.Complement G))
    W hW (ASDAdjoint.coverPoint ν C z) hwq Y₀ hsmooth
  refine ⟨Y,hY,?_⟩
  have hcont : ContinuousAt (e : X4 → ASDGeometry.Complement G) z.val := (he _ hz).continuousAt
  have hnear : ∀ᶠ x in 𝓝 z.val, Y (e x) = Y₀ (e x) := by
    have h := hcont.tendsto.eventually (show ∀ᶠ q in 𝓝 (e z.val), Y q = Y₀ q by rwa [hr z hz])
    exact h
  filter_upwards [hnear, hU.mem_nhds hz] with x hxy hx
  let w : ASDAdjoint.OffAxisSource (G := G) ν C := ⟨x,ho hx⟩
  refine ⟨ho hx,?_⟩
  change Y (ASDAdjoint.coverPoint ν C w) = ASDAdjoint.coverTangent ν C w v
  have hcover : (Subtype.val ∘ e : X4 → Completion.Ambient disk) =ᶠ[𝓝 x]
      ASDGeometry.uniformizingMap G ν C := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact congrArg Subtype.val (hr ⟨y,ho hy⟩ hy)
  have htan := original_complement_cover_mfderiv_eq_native_coverTangent G ν C w e (he x hx) hcover v
  have hleft : (e.symm : ASDGeometry.Complement G → X4) ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds (hs hx)] with y hy
    exact e.left_inv hy
  have hd := hleft.mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
  rw [mfderiv_comp x ((hinv x hx).mdifferentiableAt (by simp))
    ((he x hx).mdifferentiableAt (by simp))] at hd
  have hbi := original_smooth_local_coordinate_mfderiv_invertible e.symm (e x)
    (e.map_source (hs hx)) (hinv x hx) (by rw [e.left_inv (hs hx)]; exact he x hx)
  rw [← hr w hx, hxy]
  unfold Y₀
  rw [_root_.VectorField.mpullback_apply]
  calc
    _ = (show X4 from mfderiv (𝓡 4) (𝓡 4) e x (Z x)) := by
      apply hbi.inverse_apply_eq.mpr
      have hval := congrArg (fun L => L (Z x)) hd
      have hZval : (show X4 from Z (e.symm (e x))) = (show X4 from Z x) :=
        congrArg (fun y => (show X4 from Z y)) (e.left_inv (hs hx))
      change (show X4 from Z (e.symm (e x))) = _
      rw [hZval]
      simpa [mfderiv_id, tangentSpaceCast] using hval.symm
    _ = _ := htan

private theorem cover_local_lift_smooth
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    (E : FramedSU2Bundle.{u} disk G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle;
    ∀ {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
      (T : ASDAdjoint.Section E), ASDAdjoint.SmoothSection E J T →
      ContDiffOn ℝ ∞ (ASDAdjoint.localLift E C T) (ASDAdjoint.OffAxisSource (G := G) ν C.chart) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  intro ν omega C T hT x hx
  let O : TopologicalSpace.Opens X4 := ⟨ASDAdjoint.OffAxisSource (G := G) ν C.chart,C.offAxis_open⟩
  let z : O := ⟨x,hx⟩
  have hs : ContMDiff 𝓘(ℝ,X4) 𝓘(ℝ,Ad) ∞ (fun p : O => ASDAdjoint.localLift E C T p.val) := by
    have h := original_actual_cover_adjoint_coefficient_of_smooth_native_section E J C T hT
    convert h using 1
    funext p
    exact dite_eq_left p.property
  exact (contMDiffAt_subtype_iff.mp (hs z)).contDiffAt.contDiffWithinAt

private theorem cover_bracket
    {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
    {E : FramedSU2Bundle.{u} disk G} {ν : ℕ} {omega : ℝ} (C : ASDAdjoint.OrbifoldChart E ν omega)
    (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart)
    (a b : ASDAdjoint.Fiber E (ASDAdjoint.coverPoint ν C.chart z)) :
    C.fiberIsometry z (originalAdjointCommutator (E.Fiber _) a b) =
      originalModelCommutatorBilinear (C.fiberIsometry z a) (C.fiberIsometry z b) := by
  apply Subtype.ext
  change ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (C.fiberIsometry z _) =
    ASDAdjoint.AdjointFiber.toEnd ASDSectors.SU2Model (originalModelCommutatorBilinear _ _)
  rw [C.frame_conjugation, originalModelCommutatorBilinear_full_value, C.frame_conjugation,
    C.frame_conjugation]
  apply ContinuousLinearMap.ext
  intro x
  let U := C.unitaryFrame z
  change U (ASDAdjoint.AdjointFiber.toEnd _ a (ASDAdjoint.AdjointFiber.toEnd _ b (U.symm x)) -
      ASDAdjoint.AdjointFiber.toEnd _ b (ASDAdjoint.AdjointFiber.toEnd _ a (U.symm x))) =
    U (ASDAdjoint.AdjointFiber.toEnd _ a (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ b (U.symm x))))) -
      U (ASDAdjoint.AdjointFiber.toEnd _ b (U.symm (U (ASDAdjoint.AdjointFiber.toEnd _ a (U.symm x)))))
  simp only [map_sub, LinearIsometryEquiv.symm_apply_apply]

run_cmd recordBoundary "ACTUAL_OFF_AXIS_FIELDS_AND_BRACKET_READY"





theorem the_same_native_scalar_connection_difference_is_the_literal_first_order_cover_expression :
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
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let V := Model 4;
    let O := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : O => ASDAdjoint.coverPoint ν C.chart z;
    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let I := ContinuousLinearMap.id ℝ ad;
    ∃ (B : V → V →L[ℝ] ad →L[ℝ] ad) (gc : SmoothMetric (n := 4) V),
      ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
      (∀ z : O, ∀ v w : V,
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
        g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z v)
          (ASDAdjoint.coverTangent ν C.chart z w)) ∧
      let gram := fun x : V => (fun i j : Fin 4 =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j)) : Mat);
      let Γ := fun (i j k : Fin 4) (x : V) =>
        (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k;
      (ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, Matrix.PosDef (gram x))) ∧
      ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
        (∀ z : O, w z.val = S.weight (pc z)) →
      let Bφ := fun (i : Fin 4) (x : V) =>
        B x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • I;
      ∀ (aRef : ASDAdjoint.CovariantTensor E 1)
        (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref aRef))
        (_model : ASDAdjoint.ModelIdentification),
      ∃ α : Fin 4 → V → ad,
        (∀ i, ContDiffOn ℝ ∞ (α i) O) ∧
        (∀ i (z : O), α i z.val = C.fiberIsometry z
          (aRef (pc z) (fun _ => ASDAdjoint.coverTangent ν C.chart z (dir i)))) ∧
        let bracket := fun (i : Fin 4) (x : V) => originalModelCommutatorBilinear (α i x);
        let lower := fun (θ : V → ad) (x : V) =>
          -(∑ i : Fin 4, ∑ j : Fin 4,
            ((@Inv.inv Mat Matrix.inv (gram x)) i j) •
            (bracket i x (fderiv ℝ θ x (dir j)) + bracket j x (fderiv ℝ θ x (dir i)) +
              (fderiv ℝ (bracket j) x (dir i) + (Bφ i x).comp (bracket j x) +
                (bracket i x).comp (Bφ j x) + (bracket i x).comp (bracket j x) -
                ∑ k : Fin 4, (Γ i j k x) • bracket k x) (θ x)));
        ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
          ∀ (θ : V → ad), ContDiffOn ℝ ∞ θ U →
            (∀ z : O, θ z.val = C.fiberIsometry z (T (pc z) 0)) →
            ∀ z : O,
              let weighted := fun q : P => S.weight q • T q;
              let a := (scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref aRef) DA weighted)
                (pc z) 0;
              let b := (scalarNativeDeltaCore E J g Aref Dref weighted) (pc z) 0;
              C.fiberIsometry z (((S.weight (pc z))⁻¹) • (a-b)) = lower θ z.val := by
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
  intro E J g Aref Dref ad hS hWeight s C U V O pc Mat dir I
  obtain ⟨B,gc,hB,hg,_⟩ := same_original_raw_supplies_all_native_cover_tensor_jet_families S hS s
  refine ⟨B,gc,hB,hg,?_⟩
  intro gram Γ
  have hGram (x : V) : gram x = CovariantSobolev.metricGram gc x :=
    cover_gram_is_metric_gram gc x
  refine ⟨⟨?_, fun x _ => by rw [hGram]; exact CFCMetricReadout.metricGram_posDef gc x⟩, ?_⟩
  · apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    exact (original_cover_metric_pairing_smooth gc (dir i) (dir j)).contDiffOn
  intro w hw hwpos hwread Bφ aRef DA model
  have hGeom := original_complement_cover_local_metric_data G (Nat.ne_of_gt C.positive_order)
    C.chart g gc (fun z v y => (hg z v y).symm)
  have ha := original_actual_adjoint_connection_difference_oneform_is_native_smooth E J
    model Aref Dref aRef DA
  let α (i : Fin 4) (x : V) : ad :=
    if hx : x ∈ O then C.fiberIsometry ⟨x,hx⟩ (aRef (pc ⟨x,hx⟩)
      (fun _ => ASDAdjoint.coverTangent ν C.chart ⟨x,hx⟩ (dir i))) else 0
  have hαread (i : Fin 4) (z : O) :
      α i z.val = C.fiberIsometry z
        (aRef (pc z) (fun _ => ASDAdjoint.coverTangent ν C.chart z (dir i))) := by
    simp only [α, dite_eq_left z.property]
    rfl
  have hα (i : Fin 4) : ContDiffOn ℝ ∞ (α i) O := by
    intro x hx
    let z : O := ⟨x,hx⟩
    obtain ⟨e,L,hL,hz,hLO,hse,heval,he,_,_⟩ := hGeom z
    obtain ⟨Y,hY,hYg⟩ := constant_cover_field_germ G (Nat.ne_of_gt C.positive_order)
      C.chart e L hL hLO hse heval he z hz (dir i)
    let σ : ASDAdjoint.Section E := fun p => aRef p (fun _ => Y p)
    have hσ : ASDAdjoint.SmoothSection E J σ :=
      original_smooth_tensor_evaluated_on_global_fields E J aRef ha (fun _ => Y) (fun _ => hY)
    have hLift := cover_local_lift_smooth E J C σ hσ
    have hGerm : ASDAdjoint.localLift E C σ =ᶠ[𝓝 x] α i := by
      filter_upwards [hYg] with y hy
      obtain ⟨hyO, hyY⟩ := hy
      let z' : O := ⟨y,hyO⟩
      change ASDAdjoint.localLift E C σ z'.val = α i z'.val
      rw [hαread]
      rw [ASDAdjoint.localLift, dite_eq_left z'.property]
      change C.fiberIsometry z' (aRef (pc z') (fun _ => Y (pc z'))) = _
      rw [show Y (pc z') = ASDAdjoint.coverTangent ν C.chart z' (dir i) from hyY]
    exact (((hLift x hx).contDiffAt (C.offAxis_open.mem_nhds hx)).congr_of_eventuallyEq
      hGerm.symm).contDiffWithinAt
  refine ⟨α,hα,hαread,?_⟩
  intro bracket lower T hT θ hθ hθread z
  let x := z.val
  let q := pc z
  have hx : x ∈ U := z.property.1
  have dw := diff_at_on_open C.uniformizing_open hx hw
  have dθ := diff_at_on_open C.uniformizing_open hx hθ
  have hw0 := (hwpos x hx).ne'
  let W : ASDAdjoint.CovariantTensor E 0 := fun p => S.weight p • T p
  have hW := original_smooth_scalar_mul_tensor E J S.weight hWeight 0 T hT
  let σ : ASDAdjoint.Section E := fun p => W p 0
  have hσ := original_smooth_scalar_tensor_has_smooth_native_section E J W hW
  let θw := fun y : V => w y • θ y
  have hθw (y : O) : θw y.val = C.fiberIsometry y (σ (pc y)) := by
    change w y.val • θ y.val = _
    rw [hwread y, hθread y]
    exact ((C.fiberIsometry y).map_smul _ _).symm
  have hDσ (v : V) := actual_cover_connection_on_scalar_local_germ E J Aref Dref C B hB
    σ hσ θw O C.offAxis_open (fun _ h => h) (fun y hy => hθw ⟨y,hy⟩) z z.property v
  have hBsmooth (i : Fin 4) : ContDiffOn ℝ ∞ (bracket i) O :=
    originalModelCommutatorBilinear.contDiff.comp_contDiffOn (hα i)
  have hTangent := same_original_normal_cover_tangent_equiv G ν S.metricData hS.metric s
  rw [← hS.atlasReduction.1 s] at hTangent
  obtain ⟨et,ht⟩ := hTangent z
  have hMetric (u v : V) : originalCoverMetricLinear gc x u v = g.tensor q (et u) (et v) := by
    rw [original_cover_metric_linear_value, hg z u v, ht u, ht v]
  obtain ⟨e,L,hL,hz,hLO,hse,heval,he,hei,hem⟩ := hGeom z
  have heval' (y : V) (hy : y ∈ L) : e y = pc ⟨y,hLO hy⟩ := heval ⟨y,hLO hy⟩ hy
  have hPull (Y : CovariantSobolev.VectorField (n := 4) (M := P)) (v : V)
      (hY : ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ O,
        Y (pc ⟨y,hy⟩) = ASDAdjoint.coverTangent ν C.chart ⟨y,hy⟩ v) :
      (fun y => NormedSpace.fromTangentSpace (𝕜 := ℝ) y
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e Y y)) =ᶠ[𝓝 x] fun _ => v := by
    filter_upwards [hY,hL.mem_nhds hz] with y hy hyL
    obtain ⟨hyO,hyY⟩ := hy
    let z' : O := ⟨y,hyO⟩
    obtain ⟨d,hd⟩ := hTangent z'
    have hread := original_cover_tangent_on_pulled_back_field G ν C.chart e L hL hLO heval'
      z' hyL (he y hyL) (hei y hyL) Y
    apply d.injective
    rw [hd, hd]
    exact hread.trans hyY
  let H := AdjointHigherCovariantJets.smoothJetTensor E J g
      (ASDAdjoint.addToConnection E Aref aRef) DA W hW 2 q -
    AdjointHigherCovariantJets.smoothJetTensor E J g Aref Dref W hW 2 q
  have hH (v : Fin 2 → TangentSpace (𝓡 4) q) :
      H v = CovariantSobolev.jetAt ad g DA.val W 2 q v -
        CovariantSobolev.jetAt ad g Dref.val W 2 q v := by
    simp only [H, sub_apply, AdjointHigherCovariantJets.smoothJetTensor_full_value]
    rfl
  have hSlot (i j : Fin 4) :
      (w x)⁻¹ • C.fiberIsometry z (H ![et (dir i), et (dir j)]) =
        bracket i x (fderiv ℝ θ x (dir j)) + bracket j x (fderiv ℝ θ x (dir i)) +
          (fderiv ℝ (bracket j) x (dir i) + (Bφ i x).comp (bracket j x) +
            (bracket i x).comp (Bφ j x) + (bracket i x).comp (bracket j x) -
            ∑ k : Fin 4, (Γ i j k x) • bracket k x) (θ x) := by
    obtain ⟨X,hX,hXg⟩ := constant_cover_field_germ G (Nat.ne_of_gt C.positive_order)
      C.chart e L hL hLO hse heval he z hz (dir i)
    obtain ⟨Y,hY,hYg⟩ := constant_cover_field_germ G (Nat.ne_of_gt C.positive_order)
      C.chart e L hL hLO hse heval he z hz (dir j)
    obtain ⟨_, hXi⟩ := hXg.self_of_nhds
    obtain ⟨_, hYj⟩ := hYg.self_of_nhds
    change X q = ASDAdjoint.coverTangent ν C.chart z (dir i) at hXi
    change Y q = ASDAdjoint.coverTangent ν C.chart z (dir j) at hYj
    let γ := originalCoverChristoffelLinear gc x (dir i) (dir j)
    let LC := CovariantSobolev.leviCivitaFormula g Y X
    have hLC := original_native_levi_civita_pullback gc g e L hL x hz (he x hz) hei hem X Y
      (hX.contMDiffAt.mdifferentiableAt (by simp)) (hY.contMDiffAt.mdifferentiableAt (by simp))
    have hXc : NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e X x) = dir i :=
      (hPull X (dir i) hXg).self_of_nhds
    have hYc : NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e Y x) = dir j :=
      (hPull Y (dir j) hYg).self_of_nhds
    have hΓc : NormedSpace.fromTangentSpace (𝕜 := ℝ) x
        (_root_.VectorField.mpullback (𝓡 4) (𝓡 4) e LC x) = γ := by
      change _ = originalCoverChristoffelLinear gc x (dir i) (dir j)
      rw [← hLC, original_model_levi_civita_derivative_add_christoffel,
        (hPull Y (dir j) hYg).fderiv_eq, hXc, hYc, original_cover_christoffel_linear_value]
      simp
    have hLCnative : CovariantSobolev.leviCivitaFormula g Y X q = ASDAdjoint.coverTangent ν C.chart z γ := by
      have hread := original_cover_tangent_on_pulled_back_field G ν C.chart e L hL hLO heval'
        z hz (he x hz) (hei x hz) LC
      rw [hΓc] at hread
      exact hread.symm
    let F := (aRef q).compContinuousLinearMap (fun _ : Fin 1 => et.toContinuousLinearMap)
    let Q : V →L[ℝ] ad := (C.fiberIsometry z).toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((continuousMultilinearCurryFin1 ℝ V (ASDAdjoint.Fiber E q)) F)
    have hQ (v : V) : Q v = C.fiberIsometry z
        (aRef q (fun _ => ASDAdjoint.coverTangent ν C.chart z v)) := by
      simp only [Q, F]
      apply congrArg (C.fiberIsometry z)
      apply congrArg (aRef q)
      funext k
      fin_cases k
      exact ht v
    have hChrCoeff : originalModelCommutatorBilinear (Q γ) =
        ∑ k : Fin 4, (Γ i j k x) • bracket k x := by
      have hγ : γ = ∑ k : Fin 4, (Γ i j k x) • dir k := (coordinate_sum γ).symm
      calc
        _ = originalModelCommutatorBilinear (Q (∑ k : Fin 4, (Γ i j k x) • dir k)) :=
          congrArg (fun v => originalModelCommutatorBilinear (Q v)) hγ
        _ = _ := by
          simp only [map_sum, map_smul]
          refine Finset.sum_congr rfl ?_
          intro k _
          exact congrArg (fun a => (Γ i j k x) • originalModelCommutatorBilinear a)
            ((hQ (dir k)).trans (hαread k z).symm)
    let τ : ASDAdjoint.Section E := fun p =>
      originalAdjointCommutator (E.Fiber p) (aRef p (fun _ => Y p)) (σ p)
    have hτ : ASDAdjoint.SmoothSection E J τ :=
      original_native_smooth_adjoint_commutator_is_smooth E J _ _
        (original_smooth_tensor_evaluated_on_global_fields E J aRef ha (fun _ => Y) (fun _ => hY)) hσ
    have hτeq : ASDAdjoint.localLift E C τ =ᶠ[𝓝 x] fun y => bracket j y (θw y) := by
      filter_upwards [hYg] with y hy
      obtain ⟨hyO, hyY⟩ := hy
      let z' : O := ⟨y,hyO⟩
      change ASDAdjoint.localLift E C τ z'.val = bracket j z'.val (θw z'.val)
      rw [hθw, ASDAdjoint.localLift, dite_eq_left z'.property]
      change C.fiberIsometry z' (originalAdjointCommutator (E.Fiber (pc z'))
        (aRef (pc z') (fun _ => Y (pc z'))) (σ (pc z'))) = _
      rw [cover_bracket, hyY, ← hαread]
    have hDeriv := (hB.2.2 τ hτ z (dir i)).symm
    have heq : fderivWithin ℝ (ASDAdjoint.localLift E C τ) O x =
        fderiv ℝ (fun y => bracket j y (θw y)) x :=
      (fderivWithin_of_isOpen C.offAxis_open z.property).trans hτeq.fderiv_eq
    rw [heq, hτeq.self_of_nhds] at hDeriv
    have hDiff := original_actual_scalar_second_native_jet_connection_difference_value E J g
      Aref Dref aRef DA W hW X Y hX hY q
    change _ = Dref.val τ q (X q) +
      originalAdjointCommutator (E.Fiber q) (aRef q (fun _ => X q)) (Dref.val σ q (Y q)) +
      originalAdjointCommutator (E.Fiber q) (aRef q (fun _ => X q))
        (originalAdjointCommutator (E.Fiber q) (aRef q (fun _ => Y q)) (σ q)) -
      originalAdjointCommutator (E.Fiber q)
        (aRef q (fun _ => CovariantSobolev.leviCivitaFormula g Y X q)) (σ q) at hDiff
    have hComm (a b : ASDAdjoint.Fiber E q) :
        C.fiberIsometry z (originalAdjointCommutator (E.Fiber q) a b) =
          originalModelCommutatorBilinear (C.fiberIsometry z a) (C.fiberIsometry z b) :=
      cover_bracket C z a b
    have hθwz : C.fiberIsometry z (σ q) = θw x := (hθw z).symm
    rw [hH, ht, ht, ← hXi, ← hYj, hDiff]
    simp only [map_sub, map_add, hComm]
    rw [hXi, hYj, hLCnative, hDeriv, hDσ, hθwz, ← hαread i z, ← hαread j z, ← hQ γ, hChrCoeff]
    change (w x)⁻¹ • (_ + _ + _ - _) = _
    have hd := diff_at_on_open C.offAxis_open z.property (hBsmooth j)
    rw [← weighted_difference_slot dw dθ hw0 (B x (dir i)) (B x (dir j))
      (bracket i x) (bracket j) hd (∑ k : Fin 4, (Γ i j k x) • bracket k x)]
    change (w x)⁻¹ • _ = (w x)⁻¹ • _
    congr 1
    abel
  have hNative :
      scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref aRef) DA W q 0 -
        scalarNativeDeltaCore E J g Aref Dref W q 0 =
      -(∑ i, ∑ j, (CovariantSobolev.metricGram g q)⁻¹ i j •
        H ![CovariantSobolev.tangentFrame q i, CovariantSobolev.tangentFrame q j]) := by
    change -(∑ i, ∑ j, (CovariantSobolev.metricGram g q)⁻¹ i j •
        CovariantSobolev.jetAt ad g DA.val W 2 q
          ![CovariantSobolev.tangentFrame q i, CovariantSobolev.tangentFrame q j]) -
      -(∑ i, ∑ j, (CovariantSobolev.metricGram g q)⁻¹ i j •
        CovariantSobolev.jetAt ad g Dref.val W 2 q
          ![CovariantSobolev.tangentFrame q i, CovariantSobolev.tangentFrame q j]) = _
    simp only [hH, smul_sub, Finset.sum_sub_distrib]
    abel
  have hTrace := trace_through_cover g gc q x et hMetric H
  change C.fiberIsometry z ((S.weight q)⁻¹ •
    (scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref aRef) DA W q 0 -
      scalarNativeDeltaCore E J g Aref Dref W q 0)) = lower θ x
  rw [hNative]
  calc
    _ = C.fiberIsometry z ((S.weight q)⁻¹ •
        -(∑ i, ∑ j, (CovariantSobolev.metricGram gc x)⁻¹ i j • H ![et (dir i), et (dir j)])) :=
      congrArg (fun a : ASDAdjoint.Fiber E q => C.fiberIsometry z ((S.weight q)⁻¹ • (-a))) hTrace
    _ = _ := by
      have hInv := congrArg (fun M : Mat => @Inv.inv Mat Matrix.inv M) (hGram x).symm
      rw [hInv, ← hwread z]
      simp only [map_smul, map_neg, map_sum, smul_neg, Finset.smul_sum, lower]
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_comm ((w x)⁻¹) ((@Inv.inv Mat Matrix.inv (gram x)) i j), hSlot i j]

run_cmd recordBoundary "FULL_LITERAL_FIRST_ORDER_FORMULA"





end KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula
