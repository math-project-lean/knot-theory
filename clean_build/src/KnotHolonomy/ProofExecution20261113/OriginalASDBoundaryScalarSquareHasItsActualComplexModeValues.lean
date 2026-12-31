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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarSquareHasItsActualComplexModeValues

universe u v

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit :=
  IO.println ("B1028_" ++ label)

open scoped InnerProductSpace ComplexConjugate

run_cmd recordBoundary "COMPLEX_INNER_COMPONENTS_BEGIN"

private theorem original_complex_inner_components {F V : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal;
    ∀ (read : V ≃ₗᵢ[ℝ] WithLp 2 (F × F)),
      (∀ x, read (Complex.I • x) = WithLp.toLp 2 (-(read x).snd, (read x).fst)) →
      ∀ x y,
        (inner ℂ x y).re = inner ℝ (read x).fst (read y).fst +
            inner ℝ (read x).snd (read y).snd ∧
        (inner ℂ x y).im = -inner ℝ (read x).snd (read y).fst +
            inner ℝ (read x).fst (read y).snd := by
  let : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  intro read hI x y
  have hRead (a b : V) : inner ℝ a b = inner ℝ (read a).fst (read b).fst +
      inner ℝ (read a).snd (read b).snd :=
    (read.inner_map_map a b).symm.trans (WithLp.prod_inner_apply _ _)
  refine ⟨hRead x y, ?_⟩
  have hIm : (inner ℂ x y).im = inner ℝ (Complex.I • x) y := by
    change (inner ℂ x y).im = (inner ℂ (Complex.I • x) y).re
    rw [inner_smul_left]
    simp [Complex.mul_re]
  rw [hIm, hRead (Complex.I • x) y, hI x]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, inner_neg_left]

run_cmd recordBoundary "COMPLEX_INNER_COMPONENTS_END"
run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

theorem same_original_minimal_hessian_square_has_exact_complex_eigenmode_readout :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.BoundaryIsFlat →
  ∀ (e : Bool) (hν : 0 < (ν : ℝ)) (z₀ : Circle),
    let Kb := ASDGeometry.endKnot (K := K) e;
    let B := KnotHolonomy.Family.KnotComplement.Complement Kb;
    let μ := patchedConeMeasure Kb (ν : ℝ);
    let Color := SU2HilbertTrace.HilbertSU2;
    let EndR := Lp Color 2 μ;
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
      ∀ (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
      letI : InnerProductSpace ℝ V := InnerProductSpace.complexToReal;
      ∀ (readScalar : V ≃ₗᵢ[ℝ] WithLp 2 (EndR × EndR))
        (TB : V →ₗ.[ℂ] V) (eb : HilbertBasis ℕ ℂ V) (freq : ℕ → ℝ),
        (∀ x : V, (let c := WithLp.ofLp (readScalar x);
          readScalar ((Complex.I : ℂ) • x) = WithLp.toLp 2 (-c.2,c.1))) →
        let squared := fun (x y : EndR) =>
          ∃ h : EndH, (ι x,h) ∈ H.graph ∧ (h,ι y) ∈ H.graph;
        (∀ x y : V, (x,y) ∈ TB.graph ↔
          squared (WithLp.ofLp (readScalar x)).1 (WithLp.ofLp (readScalar y)).1 ∧
          squared (WithLp.ofLp (readScalar x)).2 (WithLp.ofLp (readScalar y)).2) →
        (∀ j, (eb j, ((freq j : ℂ)^2) • eb j) ∈ TB.graph) →
        (∀ x y z t : V, (x,y) ∈ TB.graph → (z,t) ∈ TB.graph →
          inner ℂ y z = inner ℂ x t) ∧
        (∀ x y : V, (x,y) ∈ TB.graph →
          ∀ j : ℕ, (eb.repr y) j = (freq j : ℂ)^2 * (eb.repr x) j) ∧
        (∀ (f g : ConeSmoothSection Kb Color),
          HasCompactSupport (fun p : B => f p) → HasCompactSupport (fun p : B => g p) →
          let Δf := -(div (d f));
          let Δg := -(div (d g));
          ∃ (hf : MemLp (fun p : B => f p) 2 μ) (hg : MemLp (fun p : B => g p) 2 μ)
            (hΔf : MemLp (fun p : B => Δf p) 2 μ) (hΔg : MemLp (fun p : B => Δg p) 2 μ),
            let x := readScalar.symm (WithLp.toLp 2 (hf.toLp (fun p : B => f p), hg.toLp (fun p : B => g p)));
            let y := readScalar.symm (WithLp.toLp 2 (hΔf.toLp (fun p : B => Δf p), hΔg.toLp (fun p : B => Δg p)));
            (x,y) ∈ TB.graph ∧
            ∀ j : ℕ, (eb.repr y) j = (freq j : ℂ)^2 * (eb.repr x) j)
:= by
  intro K disk ν omega S hFlat e hν z₀ Kb B μ Color EndR EndH A hA hreg cov hcov d div H
    ι hι V vNorm vInner vComplete readScalar TB eb freq hI squared hReduction hBasis
  have hGraph : (H.graph : Set (EndH × EndH)) =
      FixedCone.closedCompactHessianGraph Kb hν z₀ A hA hreg :=
    FixedCone.minimalHessian_graph Kb hν z₀ A hA hreg
  have hGreen (x y z t : EndH) (hxy : (x, y) ∈ H.graph) (hzt : (z, t) ∈ H.graph) :
      inner ℝ y z = inner ℝ x t := by
    change (x, y) ∈ (H.graph : Set (EndH × EndH)) at hxy
    change (z, t) ∈ (H.graph : Set (EndH × EndH)) at hzt
    rw [hGraph] at hxy hzt
    exact FixedCone.closedCompactHessianGraph_green Kb hν z₀ A hA hreg hxy hzt
  have hReal (x y z t : EndR) (hxy : squared x y) (hzt : squared z t) :
      inner ℝ y z = inner ℝ x t := by
    obtain ⟨u, hxu, huy⟩ := hxy
    obtain ⟨v, hzv, hvt⟩ := hzt
    calc
      _ = inner ℝ (ι y) (ι z) := (ι.inner_map_map y z).symm
      _ = inner ℝ u v := hGreen u (ι y) (ι z) v huy hzv
      _ = inner ℝ (ι x) (ι t) := hGreen (ι x) u v (ι t) hxu hvt
      _ = _ := ι.inner_map_map x t
  have hComplex (x y z t : V) (hxy : (x, y) ∈ TB.graph) (hzt : (z, t) ∈ TB.graph) :
      inner ℂ y z = inner ℂ x t := by
    obtain ⟨ha, hb⟩ := (hReduction x y).mp hxy
    obtain ⟨hc, hd⟩ := (hReduction z t).mp hzt
    change squared (readScalar x).fst (readScalar y).fst at ha
    change squared (readScalar x).snd (readScalar y).snd at hb
    change squared (readScalar z).fst (readScalar t).fst at hc
    change squared (readScalar z).snd (readScalar t).snd at hd
    obtain ⟨hyr, hyi⟩ := original_complex_inner_components readScalar hI y z
    obtain ⟨hxr, hxi⟩ := original_complex_inner_components readScalar hI x t
    apply Complex.ext
    · rw [hyr, hxr, hReal _ _ _ _ ha hc, hReal _ _ _ _ hb hd]
    · rw [hyi, hxi, hReal _ _ _ _ hb hc, hReal _ _ _ _ ha hd]
  have hModes (x y : V) (hxy : (x, y) ∈ TB.graph) (j : ℕ) :
      (eb.repr y) j = (freq j : ℂ)^2 * (eb.repr x) j := by
    have hm := hComplex (eb j) (((freq j : ℂ)^2) • eb j) x y (hBasis j) hxy
    have hs : (starRingEnd ℂ) ((freq j : ℂ)^2) = (freq j : ℂ)^2 := by
      change star ((freq j : ℂ)^2) = (freq j : ℂ)^2
      simp
    rw [eb.repr_apply_apply, eb.repr_apply_apply]
    simpa only [inner_smul_left, hs] using hm.symm
  refine ⟨hComplex, hModes, ?_⟩
  intro f g hcf hcg Δf Δg
  obtain ⟨hf, hΔf, vf, hvf₁, hvf₂, _⟩ :=
    OriginalASDBoundaryScalarLaplacianIsTheActualHessianSquareOnItsCore.same_original_flat_boundary_has_the_literal_scalar_square_in_its_minimal_graph
      S hFlat e hν z₀ ι hι f hcf
  obtain ⟨hg, hΔg, vg, hvg₁, hvg₂, _⟩ :=
    OriginalASDBoundaryScalarLaplacianIsTheActualHessianSquareOnItsCore.same_original_flat_boundary_has_the_literal_scalar_square_in_its_minimal_graph
      S hFlat e hν z₀ ι hι g hcg
  refine ⟨hf, hg, hΔf, hΔg, ?_⟩
  intro x y
  have hx : readScalar x = WithLp.toLp 2 (hf.toLp (fun p : B => f p),
      hg.toLp (fun p : B => g p)) := readScalar.apply_symm_apply _
  have hy : readScalar y = WithLp.toLp 2 (hΔf.toLp (fun p : B => Δf p),
      hΔg.toLp (fun p : B => Δg p)) := readScalar.apply_symm_apply _
  have hxy : (x, y) ∈ TB.graph := by
    apply (hReduction x y).mpr
    rw [hx, hy]
    exact ⟨⟨vf, hvf₁, hvf₂⟩, ⟨vg, hvg₁, hvg₂⟩⟩
  exact ⟨hxy, hModes x y hxy⟩
run_cmd recordBoundary "EXACT_ORIGINAL_COMPLEX_MODE_VALUES_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarSquareHasItsActualComplexModeValues
