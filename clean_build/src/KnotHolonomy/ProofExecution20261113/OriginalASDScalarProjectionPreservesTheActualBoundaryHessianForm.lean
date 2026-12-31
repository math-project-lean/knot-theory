import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarLaplacianIsTheActualHessianSquareOnItsCore

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarProjectionPreservesTheActualBoundaryHessianForm

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1113:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_dcb09cf1b1cf_B1113_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem norm_le_of_orthogonal_residual {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v y : E) (h : inner ℝ v (y - v) = 0) :
    ‖v‖ ≤ ‖y‖ := by
  have hsum : v + (y - v) = y := by abel
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ)
    v (y - v) h
  rw [hsum] at hsq
  nlinarith [norm_nonneg v, norm_nonneg y, sq_nonneg ‖y - v‖]

private theorem linear_dist_le_of_orthogonal_residual {E C : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup C] [Module ℝ C]
    (Y Z : C →ₗ[ℝ] E) (hOrth : ∀ a, inner ℝ (Z a) (Y a - Z a) = 0)
    (a b : C) :
    dist (Z a) (Z b) ≤ dist (Y a) (Y b) := by
  have hcontract := norm_le_of_orthogonal_residual _ _ (hOrth (a - b))
  simpa only [map_sub,dist_eq_norm] using hcontract

private theorem closed_graph_projection {E C : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (G : Submodule ℝ (E × E))
    (X Y Z : C → E) (P : E → E) (hP : Continuous P)
    (hGraph : (G : Set (E × E)) = closure (Set.range fun a => (X a, Y a)))
    (hProj : ∀ a, (P (X a), Z a) ∈ G)
    (hOrth : ∀ a, inner ℝ (Z a) (Y a - Z a) = 0)
    (hDist : ∀ a b, dist (Z a) (Z b) ≤ dist (Y a) (Y b))
    (x y : E) (hxy : (x,y) ∈ G) :
    ∃ v : E, (P x,v) ∈ G ∧ (x - P x,y - v) ∈ G ∧
      inner ℝ v (y - v) = 0 ∧ ‖v‖ ≤ ‖y‖ := by
  have hmem : (x,y) ∈ closure (Set.range fun a => (X a,Y a)) := by
    rw [← hGraph]
    exact hxy
  obtain ⟨s,hs,hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose a ha using hs
  have hxyLim : Tendsto (fun n => (X (a n),Y (a n))) atTop (𝓝 (x,y)) := by
    simpa only [ha] using hlim
  have hx : Tendsto (fun n => X (a n)) atTop (𝓝 x) :=
    continuous_fst.continuousAt.tendsto.comp hxyLim
  have hy : Tendsto (fun n => Y (a n)) atTop (𝓝 y) :=
    continuous_snd.continuousAt.tendsto.comp hxyLim
  have hzCauchy : CauchySeq (fun n => Z (a n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hy.cauchySeq) ε hε
    refine ⟨N,fun m hm n hn => ?_⟩
    exact lt_of_le_of_lt (hDist (a m) (a n)) (hN m hm n hn)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hzCauchy
  have hPx : Tendsto (fun n => P (X (a n))) atTop (𝓝 (P x)) :=
    hP.continuousAt.tendsto.comp hx
  have hClosed : IsClosed (G : Set (E × E)) := by
    rw [hGraph]
    exact isClosed_closure
  have hp : (P x,v) ∈ G :=
    hClosed.mem_of_tendsto (hPx.prodMk_nhds hv) (Eventually.of_forall fun n => hProj (a n))
  have hr : (x - P x,y - v) ∈ G := G.sub_mem hxy hp
  have hlimOrth := hv.inner (𝕜 := ℝ) (hy.sub hv)
  have hzeroOrth : Tendsto (fun n => inner ℝ (Z (a n)) (Y (a n) - Z (a n)))
      atTop (𝓝 0) := by
    simpa only [hOrth] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hortho : inner ℝ v (y - v) = 0 := tendsto_nhds_unique hlimOrth hzeroOrth
  exact ⟨v,hp,hr,hortho,norm_le_of_orthogonal_residual v y hortho⟩

run_cmd recordBoundary "CLOSED_GRAPH_LIMIT_END"

private theorem original_scalar_Lp_maps (K : Representative) (ν : ℝ) :
    let B := KnotHolonomy.Family.KnotComplement.Complement K
    let μ := patchedConeMeasure K ν
    let Scalar := Lp SU2HilbertTrace.HilbertSU2 2 μ
    let End := FixedCone.H K ν
    ∃ (ι : Scalar →ₗᵢ[ℝ] End) (ρ : End →L[ℝ] Scalar),
      (∀ f : Scalar, (fun p : B => ι f p) =ᵐ[μ] fun p => FixedCone.zeroFormInclusion (f p)) ∧
      (∀ x : End, (fun p : B => ρ x p) =ᵐ[μ] fun p => x p 0) ∧
      (∀ f : Scalar, ρ (ι f) = f) ∧
      (∀ (f : Scalar) (x : End), inner ℝ (ι f) x = inner ℝ f (ρ x)) := by
  intro B μ Scalar End
  let inc : Scalar →L[ℝ] End := FixedCone.zeroFormInclusion.compLpL 2 μ
  let read : SU2OneForm.RealForm →L[ℝ] SU2HilbertTrace.HilbertSU2 := PiLp.proj 2 _ 0
  let ρ : End →L[ℝ] Scalar := read.compLpL 2 μ
  have hinc (f : Scalar) :
      (fun p : B => inc f p) =ᵐ[μ] fun p => FixedCone.zeroFormInclusion (f p) :=
    FixedCone.zeroFormInclusion.coeFn_compLpL f
  have hread (x : End) : (fun p : B => ρ x p) =ᵐ[μ] fun p => x p 0 :=
    read.coeFn_compLpL x
  have hN (f : Scalar) : ‖inc f‖ = ‖f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hinc f] with p hp
    change inner ℝ (inc f p) (inc f p) = inner ℝ (f p) (f p)
    rw [hp]
    exact FixedCone.zeroFormInclusion_inner _ _
  let ι : Scalar →ₗᵢ[ℝ] End := ⟨inc.toLinearMap,hN⟩
  refine ⟨ι,ρ,hinc,hread,?_,?_⟩
  · intro f
    apply Lp.ext
    filter_upwards [hread (ι f),hinc f] with p hρ hι
    change ρ (ι f) p = f p
    rw [hρ]
    change inc f p 0 = f p
    rw [hι]
    rfl
  · intro f x
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hinc f,hread x] with p hp hx
    change inner ℝ (inc f p) (x p) = inner ℝ (f p) (ρ x p)
    rw [hp,hx,PiLp.inner_apply]
    simp [FixedCone.zeroFormInclusion,Fin.sum_univ_succ]

run_cmd recordBoundary "ACTUAL_LP_MAPS_AND_ADJOINT_END"

private theorem graph_same_input {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (T : E →ₗ.[ℝ] F) {x : E} {y z : F}
    (hy : (x,y) ∈ T.graph) (hz : (x,z) ∈ T.graph) : y = z := by
  obtain ⟨a,ha,hay⟩ := T.mem_graph_iff.mp hy
  obtain ⟨b,hb,hbz⟩ := T.mem_graph_iff.mp hz
  have h : a = b := Subtype.ext (ha.trans hb.symm)
  exact hay.symm.trans (h ▸ hbz)

private theorem orthogonal_projected_output {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →ₗ.[ℝ] E)
    (green : ∀ ⦃x y a b : E⦄, (x,y) ∈ T.graph → (a,b) ∈ T.graph →
      inner ℝ y a = inner ℝ x b)
    (ι : F →ₗᵢ[ℝ] E) (ρ : E →L[ℝ] F) (hleft : ∀ f : F, ρ (ι f) = f)
    (hadj : ∀ (f : F) (x : E), inner ℝ (ι f) x = inner ℝ f (ρ x))
    {x y z w : E} {f g : F} (hf : ρ x = f)
    (hxy : (x,y) ∈ T.graph) (hp : (ι (ρ x),z) ∈ T.graph)
    (hsqFirst : (ι f,w) ∈ T.graph) (hsqSecond : (w,ι g) ∈ T.graph) :
    inner ℝ z (y - z) = 0 := by
  subst f
  have hwz : w = z := graph_same_input T hsqFirst hp
  subst w
  have hres : (x - ι (ρ x),y - z) ∈ T.graph := T.graph.sub_mem hxy hp
  have hρ0 : ρ (x - ι (ρ x)) = 0 := by rw [map_sub,hleft,sub_self]
  calc
    inner ℝ z (y - z) = inner ℝ (ι g) (x - ι (ρ x)) := (green hsqSecond hres).symm
    _ = inner ℝ g (ρ (x - ι (ρ x))) := hadj g _
    _ = 0 := by rw [hρ0,inner_zero_right]
private theorem scalar_square_value {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hflat : S.BoundaryIsFlat)
    (e : Bool) (hν : 0 < (ν : ℝ)) (z₀ : Circle) :
    let Kb := ASDGeometry.endKnot (K := K) e
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb
    let μ := patchedConeMeasure Kb (ν : ℝ)
    let V := SU2HilbertTrace.HilbertSU2
    let EndR := Lp V 2 μ
    let EndH := FixedCone.H Kb (ν : ℝ)
    let A := (S.boundary e).val
    let hA := (S.boundary e).property.1
    let hreg := (S.boundary e).property.2
    let H := FixedCone.minimalHessian Kb hν z₀ A hA hreg
    ∀ (ι : EndR →ₗᵢ[ℝ] EndH),
      (∀ f : EndR, (fun p : B => ι f p) =ᵐ[μ] fun p => FixedCone.zeroFormInclusion (f p)) →
      ∀ (f : ConeSmoothSection Kb V), HasCompactSupport (fun p : B => f p) →
      ∃ (hf : MemLp (fun p : B => f p) 2 μ) (g : EndR) (w : EndH),
        (ι (hf.toLp (fun p : B => f p)),w) ∈ H.graph ∧ (w,ι g) ∈ H.graph := by
  intro Kb B μ V EndR EndH A hA hreg H ι hι f hfCompact
  obtain ⟨hf,hΔ,w,hwFirst,hwSecond,_⟩ :=
    OriginalASDBoundaryScalarLaplacianIsTheActualHessianSquareOnItsCore.same_original_flat_boundary_has_the_literal_scalar_square_in_its_minimal_graph
      S hflat e hν z₀ ι hι f hfCompact
  exact ⟨hf,hΔ.toLp _,w,hwFirst,hwSecond⟩

run_cmd recordBoundary "ACTUAL_SCALAR_SQUARE_TWO_GRAPH_ROWS_END"
run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem the_actual_boundary_hessian_form_splits_orthogonally_by_scalar_degree :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.BoundaryIsFlat →
  ∀ (e : Bool) (hν : 0 < (ν : ℝ)) (z₀ : Circle),
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let μ := patchedConeMeasure Kb (ν : ℝ);
    let V := SU2HilbertTrace.HilbertSU2;
    let EndR := Lp V 2 μ;
    let EndH := FixedCone.H Kb (ν : ℝ);
    let A := (S.boundary e).val;
    let hA := (S.boundary e).property.1;
    let hreg := (S.boundary e).property.2;
    let H := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
    ∃ (ι : EndR →ₗᵢ[ℝ] EndH) (ρ : EndH →L[ℝ] EndR),
      (∀ f : EndR, (fun p : B => ι f p) =ᵐ[μ] fun p => FixedCone.zeroFormInclusion (f p)) ∧
      (∀ x : EndH, (fun p : B => ρ x p) =ᵐ[μ] fun p => x p 0) ∧
      (∀ f : EndR, ρ (ι f) = f) ∧
      (∀ (f : EndR) (x : EndH), inner ℝ (ι f) x = inner ℝ f (ρ x)) ∧
      ∀ x y : EndH, (x,y) ∈ H.graph →
        ∃ v : EndH,
          (ι (ρ x),v) ∈ H.graph ∧
          (x - ι (ρ x), y - v) ∈ H.graph ∧
          inner ℝ v (y - v) = 0 ∧ ‖v‖ ≤ ‖y‖
:= by
  intro K disk ν omega S hflat e hν z₀ Kb B μ V EndR EndH A hA hreg H
  obtain ⟨ι,ρ,hι,hρ,hleft,hadj⟩ := original_scalar_Lp_maps Kb (ν : ℝ)
  refine ⟨ι,ρ,hι,hρ,hleft,hadj,?_⟩
  run_tac liftM (recordBoundary "ACTUAL_SCALAR_LP_MAPS_SELECTED")
  let Core := FixedCone.compactSmoothCore Kb (ν : ℝ) z₀
  let X : Core →ₗ[ℝ] EndH := FixedCone.compactCoreToH Kb z₀ hν
  let D := FixedCone.compactCoreHessian Kb z₀ hν A hA hreg
  let Y : Core →ₗ[ℝ] EndH := X.comp D
  let P : EndH →L[ℝ] EndH := ι.toContinuousLinearMap.comp ρ
  have hsupport (a : Core) : HasCompactSupport (fun p : B => a.val.1 p) :=
    (nativeConePair_components_hasCompactSupport Kb hν.ne' z₀ a.val a.property).1
  let scalar : Core →ₗ[ℝ] Core :=
    { toFun := fun a => ⟨(a.val.1,0),by
        change HasCompactSupport (FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
          (FixedCone.nativeZeroForm Kb (fun p : B => a.val.1 p)))
        rw [FixedCone.nativeZeroForm_coordinates]
        exact (hsupport a).comp_left (g := FixedCone.zeroFormInclusion) (map_zero _)⟩
      map_add' := fun a b => by
        apply Subtype.ext
        change (a.val.1 + b.val.1,0) = (a.val.1,0) + (b.val.1,0)
        simp
      map_smul' := fun c a => by
        apply Subtype.ext
        change (c • a.val.1,0) = c • (a.val.1,0)
        simp }
  let Z : Core →ₗ[ℝ] EndH := Y.comp scalar
  have hCoe (a : Core) :
      (fun p : B => X a p) =ᵐ[μ]
        FixedCone.fieldCoordinates Kb (ν : ℝ) z₀ (FixedCone.smoothNativeField Kb a.val) :=
    FixedCone.toH_ae Kb (ν : ℝ) z₀ _ (FixedCone.smoothNativeField_memL2 Kb hν z₀ a.val a.property)
  have hcoord (a : Core) (p : B) :
      FixedCone.fieldCoordinates Kb (ν : ℝ) z₀ (FixedCone.smoothNativeField Kb a.val) p 0 =
        a.val.1 p := rfl
  have hScalar (a : Core) (hf : MemLp (fun p : B => a.val.1 p) 2 μ) :
      ρ (X a) = hf.toLp (fun p : B => a.val.1 p) := by
    apply Lp.ext
    filter_upwards [hρ (X a),hCoe a,hf.coeFn_toLp] with p hread hX hF
    change ρ (X a) p = (hf.toLp (fun p : B => a.val.1 p)) p
    rw [hread,hX,hF]
    exact hcoord a p
  have hScalarValue (a : Core) : X (scalar a) = P (X a) := by
    apply Lp.ext
    filter_upwards [hCoe (scalar a),hι (ρ (X a)),hρ (X a),hCoe a] with p hp hI hR hX
    change X (scalar a) p = ι (ρ (X a)) p
    rw [hp,hI,hR,hX,hcoord]
    exact congrFun (FixedCone.nativeZeroForm_coordinates Kb (ν : ℝ) z₀ (fun p : B => a.val.1 p)) p
  run_tac liftM (recordBoundary "ACTUAL_CORE_PROJECTION_READ")
  have hgraph (a : Core) : (X a,Y a) ∈ H.graph := by
    change (X a,Y a) ∈ (H.graph : Set (EndH × EndH))
    rw [show (H.graph : Set (EndH × EndH)) = FixedCone.closedCompactHessianGraph Kb hν z₀ A hA hreg
      from FixedCone.minimalHessian_graph Kb hν z₀ A hA hreg]
    apply subset_closure
    exact ⟨a.val,a.property,rfl⟩
  have hProj (a : Core) : (P (X a),Z a) ∈ H.graph := by
    rw [← hScalarValue]
    exact hgraph (scalar a)
  run_tac liftM (recordBoundary "ACTUAL_CORE_GRAPH_PAIRS")
  have hGraphEq : (H.graph : Set (EndH × EndH)) =
      FixedCone.closedCompactHessianGraph Kb hν z₀ A hA hreg :=
    FixedCone.minimalHessian_graph Kb hν z₀ A hA hreg
  have hClosedPair {x y : EndH} (h : (x,y) ∈ H.graph) :
      (x,y) ∈ FixedCone.closedCompactHessianGraph Kb hν z₀ A hA hreg := by
    change (x,y) ∈ (H.graph : Set (EndH × EndH)) at h
    rwa [hGraphEq] at h
  have hGreen ⦃x y b c : EndH⦄ (hxy : (x,y) ∈ H.graph) (hbc : (b,c) ∈ H.graph) :
      inner ℝ y b = inner ℝ x c :=
    FixedCone.closedCompactHessianGraph_green Kb hν z₀ A hA hreg (hClosedPair hxy) (hClosedPair hbc)
  run_tac liftM (recordBoundary "ACTUAL_ORIGINAL_HESSIAN_GREEN")
  have hOrth (a : Core) : inner ℝ (Z a) (Y a - Z a) = 0 := by
    obtain ⟨hf,g,w,hwFirst,hwSecond⟩ := scalar_square_value S hflat e hν z₀ ι hι a.val.1 (hsupport a)
    run_tac liftM (recordBoundary "ACTUAL_CORE_SCALAR_SQUARE_APPLIED")
    exact orthogonal_projected_output H hGreen ι ρ hleft hadj
      (hScalar a hf) (hgraph a) (hProj a) hwFirst hwSecond
  run_tac liftM (recordBoundary "ACTUAL_CORE_ORTHOGONALITY")
  have hRange : (Set.range fun a : Core => (X a,Y a)) =
      FixedCone.compactHessianGraph Kb hν z₀ A hA hreg :=
    FixedCone.compactHessianGraphSubmodule_coe Kb hν z₀ A hA hreg
  run_tac liftM (recordBoundary "ACTUAL_COMPACT_GRAPH_RANGE")
  have hClosure : (H.graph : Set (EndH × EndH)) =
      closure (Set.range fun a : Core => (X a,Y a)) :=
    hGraphEq.trans (congrArg (fun g : Set (EndH × EndH) => closure g) hRange.symm)
  run_tac liftM (recordBoundary "ACTUAL_LITERAL_COMPACT_GRAPH_CLOSURE")
  have hProjectContinuous : Continuous (fun x : EndH => ι (ρ x)) :=
    ι.continuous.comp ρ.continuous
  have hProjLiteral (a : Core) : (ι (ρ (X a)),Z a) ∈ H.graph := hProj a
  run_tac liftM (recordBoundary "ACTUAL_LITERAL_PROJECTION_CONTINUITY")
  have hDist (a b : Core) : dist (Z a) (Z b) ≤ dist (Y a) (Y b) :=
    linear_dist_le_of_orthogonal_residual Y Z hOrth a b
  run_tac liftM (recordBoundary "ACTUAL_CORE_DIFFERENCE_CONTRACTION")
  intro x y hxy
  run_tac liftM (recordBoundary "ACTUAL_PUBLIC_GRAPH_POINT_INTRODUCED")
  obtain ⟨v,hv,hr,ho,hn⟩ :=
    closed_graph_projection H.graph X Y Z (fun w => ι (ρ w)) hProjectContinuous
      hClosure hProjLiteral hOrth hDist x y hxy
  run_tac liftM (recordBoundary "ACTUAL_CLOSED_GRAPH_LIMIT_APPLIED")
  exact ⟨v,hv,hr,ho,hn⟩

run_cmd recordBoundary "ACTUAL_COMPACT_AND_CLOSED_SPLIT_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarProjectionPreservesTheActualBoundaryHessianForm
