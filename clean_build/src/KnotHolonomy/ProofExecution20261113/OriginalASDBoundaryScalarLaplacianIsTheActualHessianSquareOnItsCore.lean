import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFoundation
import KnotHolonomy.Dots.Development.FixedConeBridge.NativeAngularCurvature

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarLaplacianIsTheActualHessianSquareOnItsCore

universe u

open FiberBundle
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Analysis.SU2AngularConnection
open scoped InnerProductSpace Matrix.Norms.Elementwise

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  let time ← IO.monoMsNow
  let err ← IO.getStderr
  err.putStrLn s!"B1024_BOUNDARY {label} {time}"
  err.flush

run_cmd recordBoundary "SOURCE_BEGIN"

private theorem flat_hilbert_exterior_square (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ (p : Complement K) (u w : TangentSpace (𝓡 3) p),
      complementCurvature K A p u w = 0)
    (f : ConeSmoothSection K SU2HilbertTrace.HilbertSU2) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    nativeSmoothD1 cov (nativeSmoothD0 cov hcov f) = 0 := by
  intro cov hcov
  funext p
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  rw [nativeSmoothD1_apply,nativeCovariantExteriorDerivative_apply_extend]
  simp only [nativeSmoothD0_apply,Pi.zero_apply,zero_apply]
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ,SU2HilbertTrace.HilbertSU2) ∞ (fun q : Complement K => f q) :=
    (contMDiff_trivial_section_iff (𝓡 3) SU2HilbertTrace.HilbertSU2 _).mp f.contMDiff
  have hc := hilbertNative_mlieBracket_of_flat K A hA hreg (fun q => f q) hf p
    (extend (Model 3) x) (extend (Model 3) y)
    (contMDiffAt_extend (𝓡 3) (Model 3) x)
    (contMDiffAt_extend (𝓡 3) (Model 3) y)
    (hflat p _ _)
  simp only [FiberBundle.extend_apply_self] at hc
  exact sub_eq_zero.mpr hc

private theorem flat_hilbert_curl_of_derivative (K : Representative) {nu : ℝ}
    (hnu : nu ≠ 0) (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (hflat : ∀ (p : Complement K) (u w : TangentSpace (𝓡 3) p),
      complementCurvature K A p u w = 0)
    (f : ConeSmoothSection K SU2HilbertTrace.HilbertSU2) :
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    nativeSmoothHodgeD1 K hnu z₀ cov hcov (nativeSmoothD0 cov hcov f) = 0 := by
  intro cov hcov
  have hD1 : nativeSmoothD1 cov (nativeSmoothD0 cov hcov f) = 0 :=
    flat_hilbert_exterior_square K A hA hreg hflat f
  apply ContMDiffSection.ext
  intro p
  apply ContinuousLinearMap.ext
  intro x
  rw [nativeSmoothHodgeD1_apply,hD1]
  simp [patchedConeHodgeTwo_apply]

run_cmd recordBoundary "ACTUAL_FLAT_NATIVE_EXTERIOR_SQUARE_END"

private theorem compact_scalar_memLp (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (f : ConeSmoothSection K SU2HilbertTrace.HilbertSU2)
    (h : HasCompactSupport (fun p : Complement K => f p)) :
    MemLp (fun p : Complement K => f p) 2 (patchedConeMeasure K nu) := by
  let : IsFiniteMeasure (patchedConeMeasure K nu) := patchedConeMeasure_isFinite K hnu
  exact ((contMDiff_trivial_section_iff (𝓡 3) SU2HilbertTrace.HilbertSU2 _).mp f.contMDiff).continuous.memLp_of_hasCompactSupport h

private theorem compact_core_scalar_value (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (ι : Lp SU2HilbertTrace.HilbertSU2 2 (patchedConeMeasure K nu) →ₗᵢ[ℝ]
      FixedCone.H K nu)
    (hι : ∀ g : Lp SU2HilbertTrace.HilbertSU2 2 (patchedConeMeasure K nu),
      (fun p => ι g p) =ᵐ[patchedConeMeasure K nu] fun p => FixedCone.zeroFormInclusion (g p))
    (f : ConeSmoothSection K SU2HilbertTrace.HilbertSU2)
    (hf : MemLp (fun p : Complement K => f p) 2 (patchedConeMeasure K nu))
    (u : FixedCone.compactSmoothCore K nu z₀)
    (hu : u.val = (f,0)) :
    FixedCone.compactCoreToH K z₀ hnu u = ι (hf.toLp (fun p : Complement K => f p)) := by
  have hcoord : FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K u.val) =
      fun p => FixedCone.zeroFormInclusion (f p) := by
    rw [hu]
    exact FixedCone.nativeZeroForm_coordinates K nu z₀ (fun p => f p)
  have hCoeff := FixedCone.toH_ae K nu z₀ (FixedCone.smoothNativeField K u.val)
    (FixedCone.smoothNativeField_memL2 K hnu z₀ u.val u.property)
  change (fun p => FixedCone.compactCoreToH K z₀ hnu u p) =ᵐ[patchedConeMeasure K nu]
    FixedCone.fieldCoordinates K nu z₀ (FixedCone.smoothNativeField K u.val) at hCoeff
  apply Lp.ext
  filter_upwards [hCoeff,hι (hf.toLp (fun p : Complement K => f p)),hf.coeFn_toLp] with p hU hI hF
  rw [hU,hI,hF]
  exact congrFun hcoord p

private theorem compact_core_pair_closedGraph (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (u : FixedCone.compactSmoothCore K nu z₀) :
    (FixedCone.compactCoreToH K z₀ hnu u,
      FixedCone.compactCoreToH K z₀ hnu (FixedCone.compactCoreHessian K z₀ hnu A hA hreg u)) ∈
      FixedCone.closedCompactHessianGraph K hnu z₀ A hA hreg := by
  apply subset_closure
  exact ⟨u.val,u.property,rfl⟩

run_cmd recordBoundary "COMPACT_SCALAR_VALUES_AND_ORIGINAL_GRAPH_END"

run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem same_original_flat_boundary_has_the_literal_scalar_square_in_its_minimal_graph :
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
    let cov := hilbertNativeAdjointConnection (𝓡 3) A hA;
    let hcov := hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg;
    let d := nativeSmoothD0 cov hcov;
    let div := coneSmoothCoordinateDivergence Kb hν.ne' z₀ cov hcov;
    let H := FixedCone.minimalHessian Kb hν z₀ A hA hreg;
    ∀ (ι : EndR →ₗᵢ[ℝ] EndH),
      (∀ (f : EndR), (fun p => ι f p) =ᵐ[μ] fun p => FixedCone.zeroFormInclusion (f p)) →
      ∀ (f : ConeSmoothSection Kb V), HasCompactSupport (fun p : B => f p) →
        let Δ := -(div (d f));
        ∃ (hf : MemLp (fun p : B => f p) 2 μ)
          (hΔ : MemLp (fun p : B => Δ p) 2 μ) (v : EndH),
          (ι (hf.toLp (fun p : B => f p)),v) ∈ H.graph ∧
          (v,ι (hΔ.toLp (fun p : B => Δ p))) ∈ H.graph ∧
          inner ℝ (ι (hf.toLp (fun p : B => f p))) (ι (hΔ.toLp (fun p : B => Δ p))) = ‖v‖^2
:= by
  intro K disk ν omega S hFlat e hν z₀ Kb B μ V EndR EndH A hA hreg cov hcov d div H
    ι hι f hfCompact Δ
  have hflat : ∀ (p : B) (x y : TangentSpace (𝓡 3) p),
      complementCurvature Kb A p x y = 0 := hFlat e
  have hf : MemLp (fun p : B => f p) 2 μ := compact_scalar_memLp Kb hν f hfCompact
  let core := FixedCone.compactSmoothCore Kb (ν : ℝ) z₀
  let coreH := FixedCone.compactCoreHessian Kb z₀ hν A hA hreg
  let toPhysical := FixedCone.compactCoreToH Kb z₀ hν
  let F₀ : core := ⟨(f,0),by
    change HasCompactSupport (FixedCone.fieldCoordinates Kb (ν : ℝ) z₀
      (FixedCone.nativeZeroForm Kb (fun p : B => f p)))
    rw [FixedCone.nativeZeroForm_coordinates]
    exact hfCompact.comp_left (g := FixedCone.zeroFormInclusion) (map_zero _)⟩
  let F₁ := coreH F₀
  let F₂ := coreH F₁
  have hF₁ : F₁.val = (0,-d f) := nativeConeExtendedHessian_gauge Kb hν.ne' z₀ A hA hreg f
  have hStar : nativeSmoothHodgeD1 Kb hν.ne' z₀ cov hcov (d f) = 0 :=
    flat_hilbert_curl_of_derivative Kb hν.ne' z₀ A hA hreg hflat f
  have hF₂ : F₂.val = (Δ,0) := by
    change nativeConeExtendedHessian Kb hν.ne' z₀ A hA hreg F₁.val = _
    rw [hF₁]
    change coneSmoothExtendedHessian Kb hν.ne' z₀ cov hcov (0,-d f) = (Δ,0)
    rw [coneSmoothExtendedHessian_apply]
    simp only [map_neg,map_zero,neg_zero,hStar,zero_add]
    rfl
  have hΔCompact : HasCompactSupport (fun p : B => Δ p) := by
    have hs := (nativeConePair_components_hasCompactSupport Kb hν.ne' z₀ F₂.val F₂.property).1
    rw [hF₂] at hs
    exact hs
  have hΔ : MemLp (fun p : B => Δ p) 2 μ := compact_scalar_memLp Kb hν Δ hΔCompact
  let v := toPhysical F₁
  have hZero : toPhysical F₀ = ι (hf.toLp (fun p : B => f p)) :=
    compact_core_scalar_value Kb hν z₀ ι hι f hf F₀ rfl
  have hSquare : toPhysical F₂ = ι (hΔ.toLp (fun p : B => Δ p)) :=
    compact_core_scalar_value Kb hν z₀ ι hι Δ hΔ F₂ hF₂
  have hFirst : (toPhysical F₀,v) ∈ FixedCone.closedCompactHessianGraph Kb hν z₀ A hA hreg :=
    compact_core_pair_closedGraph Kb hν z₀ A hA hreg F₀
  have hSecond : (v,toPhysical F₂) ∈ FixedCone.closedCompactHessianGraph Kb hν z₀ A hA hreg :=
    compact_core_pair_closedGraph Kb hν z₀ A hA hreg F₁
  have hEnergy : inner ℝ (toPhysical F₀) (toPhysical F₂) = ‖v‖ ^ 2 :=
    (FixedCone.closedCompactHessianGraph_green Kb hν z₀ A hA hreg hFirst hSecond).symm.trans
      (real_inner_self_eq_norm_sq v)
  refine ⟨hf,hΔ,v,?_,?_,?_⟩
  · change (ι (hf.toLp (fun p : B => f p)),v) ∈
      ((FixedCone.minimalHessian Kb hν z₀ A hA hreg).graph : Set (EndH × EndH))
    rw [FixedCone.minimalHessian_graph,← hZero]
    exact hFirst
  · change (v,ι (hΔ.toLp (fun p : B => Δ p))) ∈
      ((FixedCone.minimalHessian Kb hν z₀ A hA hreg).graph : Set (EndH × EndH))
    rw [FixedCone.minimalHessian_graph,← hSquare]
    exact hSecond
  · rw [← hZero,← hSquare]
    exact hEnergy

run_cmd recordBoundary "EXACT_ORIGINAL_MINIMAL_HESSIAN_SQUARE_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarLaplacianIsTheActualHessianSquareOnItsCore
