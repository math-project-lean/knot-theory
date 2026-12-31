import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarLaplacianIsTheActualHessianSquareOnItsCore
import KnotHolonomy.ProofExecution20261113.OriginalASDBoundarySmoothFieldsEnterTheActualMaximalHessian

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDFlatBoundaryScalarSquareHasItsActualFullL2Graph

universe u

open FiberBundle KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.FixedConeFamilyBridge
open KnotHolonomy.Analysis.SU2AngularConnection
open scoped InnerProductSpace Matrix.Norms.Elementwise

private def recordBoundary (label : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn ("B1106:" ++ label ++ ":NOT_PASS")
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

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

private theorem zero_form_physical_value (K : Representative) {ν : ℝ} (z₀ : Circle)
    (ι : Lp SU2HilbertTrace.HilbertSU2 2 (patchedConeMeasure K ν) →ₗᵢ[ℝ] FixedCone.H K ν)
    (hι : ∀ g : Lp SU2HilbertTrace.HilbertSU2 2 (patchedConeMeasure K ν),
      (fun p => ι g p) =ᵐ[patchedConeMeasure K ν] fun p => FixedCone.zeroFormInclusion (g p))
    (f : ConeSmoothSection K SU2HilbertTrace.HilbertSU2)
    (hf : MemLp (fun p : Complement K => f p) 2 (patchedConeMeasure K ν)) :
    ∃ h : FixedCone.NativeMemL2 K ν z₀ (FixedCone.smoothNativeField K (f,0)),
      FixedCone.toH K ν z₀ (FixedCone.smoothNativeField K (f,0)) h =
        ι (hf.toLp (fun p : Complement K => f p)) := by
  have hcoord : FixedCone.fieldCoordinates K ν z₀ (FixedCone.smoothNativeField K (f,0)) =
      fun p => FixedCone.zeroFormInclusion (f p) :=
    FixedCone.nativeZeroForm_coordinates K ν z₀ (fun p => f p)
  have h : FixedCone.NativeMemL2 K ν z₀ (FixedCone.smoothNativeField K (f,0)) := by
    change MemLp (FixedCone.fieldCoordinates K ν z₀ (FixedCone.smoothNativeField K (f,0))) 2
      (patchedConeMeasure K ν)
    rw [hcoord]
    exact FixedCone.zeroFormInclusion.comp_memLp' hf
  refine ⟨h, Lp.ext ?_⟩
  filter_upwards [FixedCone.toH_ae K ν z₀ (FixedCone.smoothNativeField K (f,0)) h,
    hι (hf.toLp (fun p : Complement K => f p)), hf.coeFn_toLp] with p hH hI hF
  rw [hH, hI, hF]
  exact congrFun hcoord p

run_cmd recordBoundary "FLAT_NATIVE_SQUARE_AND_SCALAR_VALUES_DONE"

theorem same_original_flat_scalar_with_actual_L2_jets_is_in_the_minimal_hessian_square :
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
    H.adjoint = H →
    ∀ (ι : EndR →ₗᵢ[ℝ] EndH),
      (∀ (f : EndR), (fun p => ι f p) =ᵐ[μ] fun p => FixedCone.zeroFormInclusion (f p)) →
      ∀ (f : ConeSmoothSection Kb V),
        let Δ := -(div (d f));
        let middle := FixedCone.smoothNativeField Kb (0,-d f);
        ∀ (hf : MemLp (fun p : B => f p) 2 μ)
          (hΔ : MemLp (fun p : B => Δ p) 2 μ)
          (hm : FixedCone.NativeMemL2 Kb (ν : ℝ) z₀ middle),
          let v := FixedCone.toH Kb (ν : ℝ) z₀ middle hm;
          (ι (hf.toLp (fun p : B => f p)),v) ∈ H.graph ∧
          (v,ι (hΔ.toLp (fun p : B => Δ p))) ∈ H.graph ∧
          inner ℝ (ι (hf.toLp (fun p : B => f p))) (ι (hΔ.toLp (fun p : B => Δ p))) = ‖v‖^2 := by
  intro K disk ν omega S hFlat e hν z₀ Kb B μ V EndR EndH A hA hreg cov hcov d div H
    hSelf ι hι f Δ middle hf hΔ hm v
  let Hess := nativeConeExtendedHessian Kb hν.ne' z₀ A hA hreg
  let F₀ : FixedCone.SmoothExtended Kb := (f, 0)
  let F₁ : FixedCone.SmoothExtended Kb := (0, -d f)
  let F₂ : FixedCone.SmoothExtended Kb := (Δ, 0)
  have hflat : ∀ (p : B) (x y : TangentSpace (𝓡 3) p),
      complementCurvature Kb A p x y = 0 := hFlat e
  have hF₁ : Hess F₀ = F₁ := nativeConeExtendedHessian_gauge Kb hν.ne' z₀ A hA hreg f
  have hStar : nativeSmoothHodgeD1 Kb hν.ne' z₀ cov hcov (d f) = 0 :=
    flat_hilbert_curl_of_derivative Kb hν.ne' z₀ A hA hreg hflat f
  have hF₂ : Hess F₁ = F₂ := by
    change coneSmoothExtendedHessian Kb hν.ne' z₀ cov hcov (0,-d f) = (Δ,0)
    rw [coneSmoothExtendedHessian_apply]
    simp only [map_neg, map_zero, neg_zero, hStar, zero_add]
    rfl
  obtain ⟨hF₀L2, hZero⟩ := zero_form_physical_value Kb z₀ ι hι f hf
  obtain ⟨hF₂L2, hSquare⟩ := zero_form_physical_value Kb z₀ ι hι Δ hΔ
  let L2 := FixedCone.NativeMemL2 Kb (ν : ℝ) z₀
  let toH := FixedCone.toH Kb (ν : ℝ) z₀
  let native := FixedCone.smoothNativeField Kb
  have hMax : FixedCone.maximalHessian Kb hν z₀ A hA hreg = H :=
    (native_minimalHessian_adjoint_eq_maximal Kb hν z₀ A hA hreg).symm.trans hSelf
  have hPair (a b : FixedCone.SmoothExtended Kb) (hab : Hess a = b)
      (ha : L2 (native a)) (hb : L2 (native b)) :
      (toH (native a) ha, toH (native b) hb) ∈ H.graph := by
    subst b
    rw [← hMax]
    exact OriginalASDBoundarySmoothFieldsEnterTheActualMaximalHessian.same_original_smooth_boundary_field_with_L2_native_output_enters_maximal_graph
      S e hν z₀ a ha hb
  have hFirst : (ι (hf.toLp (fun p : B => f p)), v) ∈ H.graph := by
    rw [← hZero]
    exact hPair F₀ F₁ hF₁ hF₀L2 hm
  have hSecond : (v, ι (hΔ.toLp (fun p : B => Δ p))) ∈ H.graph := by
    rw [← hSquare]
    exact hPair F₁ F₂ hF₂ hm hF₂L2
  refine ⟨hFirst, hSecond, ?_⟩
  change (ι (hf.toLp (fun p : B => f p)), v) ∈
    ((FixedCone.minimalHessian Kb hν z₀ A hA hreg).graph : Set (EndH × EndH)) at hFirst
  change (v, ι (hΔ.toLp (fun p : B => Δ p))) ∈
    ((FixedCone.minimalHessian Kb hν z₀ A hA hreg).graph : Set (EndH × EndH)) at hSecond
  rw [FixedCone.minimalHessian_graph] at hFirst hSecond
  exact (FixedCone.closedCompactHessianGraph_green Kb hν z₀ A hA hreg hFirst hSecond).symm.trans
    (real_inner_self_eq_norm_sq v)

run_cmd recordBoundary "EXACT_MINIMAL_GRAPH_AND_ENERGY_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalASDFlatBoundaryScalarSquareHasItsActualFullL2Graph
