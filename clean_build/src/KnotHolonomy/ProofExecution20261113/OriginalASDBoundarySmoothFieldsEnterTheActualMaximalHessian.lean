import KnotHolonomy.ProofExecution20261113.OriginalASDBoundaryScalarLaplacianIsTheActualHessianSquareOnItsCore
import KnotHolonomy.ProofExecution20261113.OriginalASDEndHessianCylinderParametrix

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDBoundarySmoothFieldsEnterTheActualMaximalHessian

universe u

open _root_.Topology KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection
open scoped InnerProductSpace Matrix Matrix.Norms.Elementwise

private def recordBoundary (label : String) : IO Unit := do
  let err ← IO.getStderr
  err.putStrLn ("B1103:" ++ label ++ ":NOT_PASS")
  err.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"

private theorem pairing_eq_on_test_support (K : Representative) {ν : ℝ} (hν : ν ≠ 0)
    (z₀ : Circle) (a b v : FixedCone.NativeField K)
    (ha : FixedCone.NativeMemL2 K ν z₀ a) (hb : FixedCone.NativeMemL2 K ν z₀ b)
    (hv : FixedCone.NativeMemL2 K ν z₀ v) (C : Set (Complement K))
    (heq : ∀ p ∈ C, a p = b p) (hC : tsupport (FixedCone.fieldCoordinates K ν z₀ v) ⊆ C) :
    ⟪FixedCone.toH K ν z₀ a ha, FixedCone.toH K ν z₀ v hv⟫_ℝ =
      ⟪FixedCone.toH K ν z₀ b hb, FixedCone.toH K ν z₀ v hv⟫_ℝ := by
  rw [FixedCone.toH_inner K hν, FixedCone.toH_inner K hν]
  apply integral_congr_ae
  filter_upwards [] with p
  by_cases hp : p ∈ C
  · rw [heq p hp]
  · have hz : FixedCone.fieldCoordinates K ν z₀ v p = 0 :=
      notMem_support.mp (fun hs => hp (hC (subset_tsupport _ hs)))
    rw [← FixedCone.fiberCoordinates_inner K hν, ← FixedCone.fiberCoordinates_inner K hν]
    change ⟪FixedCone.fiberCoordinates K ν z₀ p (a p), FixedCone.fieldCoordinates K ν z₀ v p⟫_ℝ =
      ⟪FixedCone.fiberCoordinates K ν z₀ p (b p), FixedCone.fieldCoordinates K ν z₀ v p⟫_ℝ
    simp only [hz, inner_zero_right]

private theorem localize_smooth_field (K : Representative) {ν : ℝ} (hν : 0 < ν)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ∀ p v, A p v ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun q : TangentBundle (𝓡 3) (Complement K) => A q.proj q.2))
    (f : FixedCone.SmoothExtended K) {C : Set (Complement K)} (hC : IsCompact C) :
    ∃ g : FixedCone.SmoothExtended K,
      HasCompactSupport (FixedCone.fieldCoordinates K ν z₀ (FixedCone.smoothNativeField K g)) ∧
      (∀ p ∈ C, FixedCone.smoothNativeField K g p = FixedCone.smoothNativeField K f p) ∧
      (∀ p ∈ C,
        FixedCone.smoothNativeField K (nativeConeExtendedHessian K hν.ne' z₀ A hA hreg g) p =
          FixedCone.smoothNativeField K (nativeConeExtendedHessian K hν.ne' z₀ A hA hreg f) p) := by
  let : LocallyCompactSpace (Complement K) := (complement_isOpen K).locallyCompactSpace
  let : SecondCountableTopology (Complement K) :=
    (complementCoordinateDiffeomorph K z₀).toHomeomorph.isEmbedding.secondCountableTopology
  obtain ⟨O, hO, hCO, hcO⟩ := exists_isOpen_superset_and_isCompact_closure hC
  obtain ⟨χ, hχone, hχzero, _⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := (⊤ : ℕ∞)) (t := closure O)
      hC.isClosed (hCO.trans (interior_maximal subset_closure hO))
  let g : FixedCone.SmoothExtended K :=
    (⟨fun p => χ p • f.1 p, χ.contMDiff.smul_section f.1.contMDiff⟩,
      ⟨fun p => χ p • f.2 p, χ.contMDiff.smul_section f.2.contMDiff⟩)
  have g_apply (p : Complement K) :
      FixedCone.smoothNativeField K g p = (χ p • f.1 p, χ p • f.2 p) := rfl
  have g_eq (p : Complement K) (hp : χ p = 1) :
      FixedCone.smoothNativeField K g p = FixedCone.smoothNativeField K f p := by
    calc
      _ = (χ p • f.1 p, χ p • f.2 p) := g_apply p
      _ = _ := by simp [hp, FixedCone.smoothNativeField]
  refine ⟨g, HasCompactSupport.of_support_subset_isCompact hcO ?_, ?_, ?_⟩
  · intro p hp
    by_contra hpo
    apply hp
    change FixedCone.fiberCoordinates K ν z₀ p (FixedCone.smoothNativeField K g p) = 0
    rw [g_apply, hχzero p hpo]
    simp [FixedCone.fiberCoordinates]
  · intro p hp
    exact g_eq p ((hχone.filter_mono (nhds_le_nhdsSet hp)).self_of_nhds)
  · intro p hp
    have hnear := hχone.filter_mono (nhds_le_nhdsSet hp)
    have hfirst : ∀ᶠ q in 𝓝 p, (g - f).1 q = 0 := by
      filter_upwards [hnear] with q hq
      change χ q • f.1 q - f.1 q = 0
      rw [hq, one_smul, sub_self]
    have hsecond : ∀ᶠ q in 𝓝 p, (g - f).2 q = 0 := by
      filter_upwards [hnear] with q hq
      change χ q • f.2 q - f.2 q = 0
      rw [hq, one_smul, sub_self]
    let B := nativeConeExtendedHessian K hν.ne' z₀ A hA hreg
    have hz := nativeConeExtendedHessian_locality K hν.ne' z₀ A hA hreg (g - f) hfirst hsecond
    change (B (g - f)).1 p = 0 ∧ (B (g - f)).2 p = 0 at hz
    have hmap : B (g - f) = B g - B f := LinearMap.map_sub B g f
    rw [hmap] at hz
    change (B g).1 p - (B f).1 p = 0 ∧ (B g).2 p - (B f).2 p = 0 at hz
    exact Prod.ext (sub_eq_zero.mp hz.1) (sub_eq_zero.mp hz.2)

run_cmd recordBoundary "ACTUAL_LOCALIZATION_DONE"

theorem same_original_smooth_boundary_field_with_L2_native_output_enters_maximal_graph :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    ∀ (e : Bool) (hν : 0 < (ν : ℝ)) (z₀ : Circle),
      let Kb := ASDGeometry.endKnot (K := K) e;
      let A := (S.boundary e).val;
      let hA := (S.boundary e).property.1;
      let hreg := (S.boundary e).property.2;
      let B := nativeConeExtendedHessian Kb hν.ne' z₀ A hA hreg;
      let V := FixedCone.smoothNativeField Kb;
      let L2 := FixedCone.NativeMemL2 Kb (ν : ℝ) z₀;
      let toH := FixedCone.toH Kb (ν : ℝ) z₀;
      let Hmax := FixedCone.maximalHessian Kb hν z₀ A hA hreg;
      ∀ (f : FixedCone.SmoothExtended Kb) (hf : L2 (V f)) (hBf : L2 (V (B f))),
        (toH (V f) hf, toH (V (B f)) hBf) ∈ Hmax.graph := by
  intro K disk ν omega S e hν z₀ Kb A hA hreg B V L2 toH Hmax f hf hBf
  change (toH (V f) hf, toH (V (B f)) hBf) ∈
    ((FixedCone.maximalHessian Kb hν z₀ A hA hreg).graph :
      Set (FixedCone.H Kb (ν : ℝ) × FixedCone.H Kb (ν : ℝ)))
  rw [FixedCone.maximalHessian_graph]
  intro u hu
  let C := tsupport (FixedCone.fieldCoordinates Kb (ν : ℝ) z₀ (V u))
  obtain ⟨g, hg, hgf, hBgf⟩ := localize_smooth_field Kb hν z₀ A hA hreg f (C := C) hu
  have hU := FixedCone.smoothNativeField_memL2 Kb hν z₀ u hu
  have hBU := FixedCone.compactHessian_output_memL2 Kb hν z₀ A hA hreg u hu
  have hG := FixedCone.smoothNativeField_memL2 Kb hν z₀ g hg
  have hBG := FixedCone.compactHessian_output_memL2 Kb hν z₀ A hA hreg g hg
  have htest : tsupport (FixedCone.fieldCoordinates Kb (ν : ℝ) z₀ (V (B u))) ⊆ C :=
    nativeConeExtendedHessian_tsupport Kb hν.ne' z₀ A hA hreg u
  have hr : (toH (V g) hG, toH (V (B g)) hBG) ∈
      FixedCone.compactHessianGraph Kb hν z₀ A hA hreg := ⟨g, hg, rfl⟩
  have hs : (toH (V u) hU, toH (V (B u)) hBU) ∈
      FixedCone.compactHessianGraph Kb hν z₀ A hA hreg := ⟨u, hu, rfl⟩
  have hGreen := FixedCone.compactHessianGraph_green Kb hν z₀ A hA hreg hr hs
  change ⟪toH (V (B f)) hBf, toH (V u) hU⟫_ℝ =
    ⟪toH (V f) hf, toH (V (B u)) hBU⟫_ℝ
  calc
    _ = ⟪toH (V (B g)) hBG, toH (V u) hU⟫_ℝ :=
      (pairing_eq_on_test_support Kb hν.ne' z₀ _ _ _ hBG hBf hU C hBgf (Subset.rfl)).symm
    _ = ⟪toH (V g) hG, toH (V (B u)) hBU⟫_ℝ := hGreen
    _ = _ := pairing_eq_on_test_support Kb hν.ne' z₀ _ _ _ hG hf hBU C hgf htest

run_cmd recordBoundary "EXACT_MAXIMAL_GRAPH_DONE"

end KnotHolonomy.ProofExecution20261113.OriginalASDBoundarySmoothFieldsEnterTheActualMaximalHessian
