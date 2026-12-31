import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarLaplacianIsTheActualHessianSquareOnItsCore
import KnotHolonomy.Dots.Development.SingularAnalysis.FixedConeBoundedGraphApproximation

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBoundedEndSlicesEnterTheActualTwoMinimalHessianGraphs

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn s!"B1241:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

open Lean in
local macro "actual_flat_curl_of_derivative" : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarLaplacianIsTheActualHessianSquareOnItsCore
  return mkIdent ((Name.mkNum (`_private ++ mod) 0).append (mod ++ `flat_hilbert_curl_of_derivative))

private theorem bounded_scalar_memLp (K : Representative) {ν : ℝ} (hν : 0 < ν) (z₀ : Circle)
    (a : ConeSmoothSection K SU2HilbertTrace.HilbertSU2) (M : ℝ)
    (h : ∀ p, ‖FixedCone.fieldCoordinates K ν z₀ (FixedCone.smoothNativeField K (a,0)) p‖ ≤ M) :
    MemLp (fun p => a p) 2 (patchedConeMeasure K ν) := by
  letI : IsFiniteMeasure (patchedConeMeasure K ν) := patchedConeMeasure_isFinite K hν
  have hcoord : FixedCone.fieldCoordinates K ν z₀ (FixedCone.smoothNativeField K (a,0)) =
      fun p => FixedCone.zeroFormInclusion (a p) :=
    FixedCone.nativeZeroForm_coordinates K ν z₀ (fun p => a p)
  have ha := ((contMDiff_trivial_section_iff (𝓡 3) SU2HilbertTrace.HilbertSU2 _).mp
    a.contMDiff).continuous
  apply MemLp.of_bound ha.aestronglyMeasurable M
  refine Eventually.of_forall fun p => ?_
  simpa only [hcoord, FixedCone.zeroFormInclusion_norm] using h p

private theorem scalar_endpoint (K : Representative) (ν : ℝ) (z₀ : Circle)
    (a : ConeSmoothSection K SU2HilbertTrace.HilbertSU2)
    (h : MemLp (fun p => a p) 2 (patchedConeMeasure K ν))
    (hn : FixedCone.NativeMemL2 K ν z₀ (FixedCone.smoothNativeField K (a,0)))
    (ι : Lp SU2HilbertTrace.HilbertSU2 2 (patchedConeMeasure K ν) →ₗᵢ[ℝ] FixedCone.H K ν)
    (hι : ∀ z : Lp SU2HilbertTrace.HilbertSU2 2 (patchedConeMeasure K ν),
      (fun p => ι z p) =ᵐ[patchedConeMeasure K ν] fun p => FixedCone.zeroFormInclusion (z p)) :
    FixedCone.toH K ν z₀ (FixedCone.smoothNativeField K (a,0)) hn =
      ι (h.toLp (fun p => a p)) := by
  have hcoord : FixedCone.fieldCoordinates K ν z₀ (FixedCone.smoothNativeField K (a,0)) =
      fun p => FixedCone.zeroFormInclusion (a p) :=
    FixedCone.nativeZeroForm_coordinates K ν z₀ (fun p => a p)
  apply Lp.ext
  filter_upwards [FixedCone.toH_ae K ν z₀ (FixedCone.smoothNativeField K (a,0)) hn,
    hι (h.toLp (fun p => a p)), h.coeFn_toLp] with p hp hi ha
  rw [hp, hi, ha]
  exact congrFun hcoord p

set_option linter.unusedVariables false in
set_option linter.tacticAnalysis.introMerge false in
set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
theorem the_same_bounded_end_slices_have_their_actual_two_angular_graphs :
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
      ∀ (f : ConeSmoothSection Kb V),
        let Δ := -(div (d f));
        let q0 : FixedCone.SmoothExtended Kb := (f,0);
        let q1 : FixedCone.SmoothExtended Kb := (0,-d f);
        let q2 : FixedCone.SmoothExtended Kb := (Δ,0);
        let field := FixedCone.smoothNativeField Kb;
        let coord := FixedCone.fieldCoordinates Kb (ν : ℝ) z₀;
        ∀ M : ℝ, 0 ≤ M →
          (∀ p : B, ‖coord (field q0) p‖ ≤ M ∧ ‖coord (field q1) p‖ ≤ M ∧
            ‖coord (field q2) p‖ ≤ M) →
          ∃ (hf : MemLp (fun p : B => f p) 2 μ)
            (hΔ : MemLp (fun p : B => Δ p) 2 μ)
            (h1 : FixedCone.NativeMemL2 Kb (ν : ℝ) z₀ (field q1)),
            let v := FixedCone.toH Kb (ν : ℝ) z₀ (field q1) h1;
            (ι (hf.toLp (fun p : B => f p)),v) ∈ H.graph ∧
            (v,ι (hΔ.toLp (fun p : B => Δ p))) ∈ H.graph ∧
            inner ℝ (ι (hf.toLp (fun p : B => f p))) (ι (hΔ.toLp (fun p : B => Δ p))) = ‖v‖^2 := by
  intro K disk ν omega S hFlat e hν z₀ Kb B μ V EndR EndH A hA hreg cov hcov d div H
    ι hι f Δ q0 q1 q2 field coord M hM hBound
  letI : IsFiniteMeasure μ := patchedConeMeasure_isFinite Kb hν
  have hF0 : ∀ p : B, ‖coord (field q0) p‖ ≤ M := fun p => (hBound p).1
  have hF1 : ∀ p : B, ‖coord (field q1) p‖ ≤ M := fun p => (hBound p).2.1
  have hF2 : ∀ p : B, ‖coord (field q2) p‖ ≤ M := fun p => (hBound p).2.2
  have hL2 (q : FixedCone.SmoothExtended Kb) (hq : ∀ p : B, ‖coord (field q) p‖ ≤ M) :
      FixedCone.NativeMemL2 Kb (ν : ℝ) z₀ (field q) := by
    change MemLp (coord (field q)) 2 μ
    have hc : Continuous (coord (field q)) :=
      FixedCone.smoothNativeField_coordinates_continuous Kb hν.ne' z₀ q
    exact MemLp.of_bound hc.aestronglyMeasurable M (Eventually.of_forall hq)
  have h0 := hL2 q0 hF0
  have h1 := hL2 q1 hF1
  have h2 := hL2 q2 hF2
  have hf : MemLp (fun p : B => f p) 2 μ := bounded_scalar_memLp Kb hν z₀ f M hF0
  have hΔ : MemLp (fun p : B => Δ p) 2 μ := bounded_scalar_memLp Kb hν z₀ Δ M hF2
  run_tac liftM (recordBoundary "ACTUAL_BOUNDED_NATIVE_L2_FIELDS")
  let actual := nativeConeExtendedHessian Kb hν.ne' z₀ A hA hreg
  have hOut0 : actual q0 = q1 :=
    nativeConeExtendedHessian_gauge Kb hν.ne' z₀ A hA hreg f
  have hflat : ∀ (p : B) (x y : TangentSpace (𝓡 3) p),
      complementCurvature Kb A p x y = 0 := hFlat e
  have hCurl : nativeSmoothHodgeD1 Kb hν.ne' z₀ cov hcov (d f) = 0 :=
    actual_flat_curl_of_derivative Kb hν.ne' z₀ A hA hreg hflat f
  have hOut1 : actual q1 = q2 := by
    change coneSmoothExtendedHessian Kb hν.ne' z₀ cov hcov (0,-d f) = (Δ,0)
    rw [coneSmoothExtendedHessian_apply]
    simp only [map_neg,map_zero,neg_zero,hCurl,zero_add]
    rfl
  run_tac liftM (recordBoundary "SAME_FLAT_HESSIAN_OUTPUTS")
  have hPair (q q' : FixedCone.SmoothExtended Kb) (he : actual q = q')
      (hq : FixedCone.NativeMemL2 Kb (ν : ℝ) z₀ (field q))
      (hq' : FixedCone.NativeMemL2 Kb (ν : ℝ) z₀ (field q'))
      (hbound : ∀ p : B, ‖coord (field q) p‖ ≤ M) :
      (FixedCone.toH Kb (ν : ℝ) z₀ (field q) hq,
        FixedCone.toH Kb (ν : ℝ) z₀ (field q') hq') ∈
        FixedCone.closedCompactHessianGraph Kb hν z₀ A hA hreg := by
    subst q'
    exact FixedCone.boundedInner_smooth_mem_closedCompactHessianGraph Kb hν z₀ A hA hreg
      q hq hq' M hM (fun p _ => hbound p)
  have hFirst := hPair q0 q1 hOut0 h0 h1 hF0
  have hSecond := hPair q1 q2 hOut1 h1 h2 hF1
  have hx0 : FixedCone.toH Kb (ν : ℝ) z₀ (field q0) h0 = ι (hf.toLp (fun p : B => f p)) :=
    scalar_endpoint Kb (ν : ℝ) z₀ f hf h0 ι hι
  have hx2 : FixedCone.toH Kb (ν : ℝ) z₀ (field q2) h2 = ι (hΔ.toLp (fun p : B => Δ p)) :=
    scalar_endpoint Kb (ν : ℝ) z₀ Δ hΔ h2 ι hι
  run_tac liftM (recordBoundary "SAME_TWO_CLOSED_COMPACT_GRAPH_PAIRS")
  refine ⟨hf,hΔ,h1,?_⟩
  intro v
  refine ⟨?_,?_,?_⟩
  · change (ι (hf.toLp (fun p : B => f p)),v) ∈
      ((FixedCone.minimalHessian Kb hν z₀ A hA hreg).graph : Set (EndH × EndH))
    rw [FixedCone.minimalHessian_graph, ← hx0]
    exact hFirst
  · change (v,ι (hΔ.toLp (fun p : B => Δ p))) ∈
      ((FixedCone.minimalHessian Kb hν z₀ A hA hreg).graph : Set (EndH × EndH))
    rw [FixedCone.minimalHessian_graph, ← hx2]
    exact hSecond
  · rw [← hx0, ← hx2]
    exact (FixedCone.closedCompactHessianGraph_green Kb hν z₀ A hA hreg hFirst hSecond).symm.trans
      (real_inner_self_eq_norm_sq v)

run_cmd recordBoundary "SAME_MINIMAL_HESSIAN_SQUARE_AND_ENERGY"

end KnotHolonomy.ProofExecution20261113.OriginalASDBoundedEndSlicesEnterTheActualTwoMinimalHessianGraphs
