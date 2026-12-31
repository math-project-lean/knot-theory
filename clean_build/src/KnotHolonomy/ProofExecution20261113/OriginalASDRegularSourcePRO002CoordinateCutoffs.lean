import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Set Filter Function Manifold
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoordinateCutoffs

/-- Four global smooth compact cutoffs agree with the same anchored chart
coordinates on one open neighbourhood. Their differentials are consequently
the literal differentials of those anchored coordinates there. -/
theorem the_same_fixed_chart_has_four_actual_smooth_coordinate_cutoffs
    (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ M] [T2Space M]
    (a : M) :
    ∃ (U : Set M) (χ : Fin 4 → M → ℝ),
      IsOpen U ∧ a ∈ U ∧ U ⊆ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) a).source ∧
      (∀ i, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ,ℝ) ∞ (χ i) ∧
        HasCompactSupport (χ i)) ∧
      ∀ (q : M), q ∈ U → ∀ i : Fin 4,
        (χ i =ᶠ[𝓝 q] fun p => (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) a p) i) ∧
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ,ℝ) (χ i) q =
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ,ℝ)
            (fun p => (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) a p) i) q := by
  classical
  let I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
  let β : SmoothBumpFunction I a := Classical.choice inferInstance
  let U : Set M := interior {q | β q = 1} ∩ (chartAt (EuclideanSpace ℝ (Fin 4)) a).source
  let χ (i : Fin 4) (q : M) : ℝ := β q • (extChartAt I a q) i
  have hU : IsOpen U := isOpen_interior.inter (chartAt _ a).open_source
  have ha : a ∈ U :=
    ⟨mem_interior_iff_mem_nhds.mpr β.eventuallyEq_one, mem_chart_source _ a⟩
  have hSub : U ⊆ (extChartAt I a).source := by
    simpa only [extChartAt_source] using
      (inter_subset_right : U ⊆ (chartAt (EuclideanSpace ℝ (Fin 4)) a).source)
  have hSmooth (i : Fin 4) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (χ i) := by
    let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      PiLp.proj 2 (fun _ : Fin 4 => ℝ) i
    exact β.contMDiff_smul (L.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt)
  have hCompact (i : Fin 4) : HasCompactSupport (χ i) := β.hasCompactSupport.smul_right
  refine ⟨U,χ,hU,ha,hSub,fun i => ⟨hSmooth i,hCompact i⟩,?_⟩
  intro q hq i
  have hEq : EqOn (χ i) (fun p => (extChartAt I a p) i) U := by
    intro p hp
    have hβ : β p = 1 := (interior_subset (s := {q : M | β q = 1})) hp.1
    change β p • (extChartAt I a p) i = _
    rw [hβ,one_smul]
  have hGerm : χ i =ᶠ[𝓝 q] (fun p => (extChartAt I a p) i) :=
    hEq.eventuallyEq_of_mem (hU.mem_nhds hq)
  refine ⟨hGerm,?_⟩
  have hDer := hGerm.mfderiv_eq (I := I) (I' := 𝓘(ℝ,ℝ))
  ext v
  exact congrArg (fun L => L v) hDer

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002CoordinateCutoffs
