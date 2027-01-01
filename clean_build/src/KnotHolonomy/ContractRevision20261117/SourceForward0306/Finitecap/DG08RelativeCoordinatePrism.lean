import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Metric
open scoped ContDiff Topology unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08

variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  [SigmaCompactSpace M] [T2Space M]

/-- The relative smoothing step in one convex coordinate ball.  Its straight prism
never leaves that ball and fixes the closed set where the coordinate map was
already smooth near the set. This does not assert a global chart or an embedding. -/
theorem relative_coordinate_ball_smoothing (IM : ModelWithCorners ℝ E H) [IsManifold IM ∞ M]
    (f : C(M,F)) (c : F) (r₀ r : ℝ) (hr : r₀ < r)
    (hf : ∀ p, dist (f p) c < r₀)
    {S U : Set M} (hS : IsClosed S) (hU : U ∈ nhdsSet S)
    (hSmooth : ContMDiffOn IM (modelWithCornersSelf ℝ F) ∞ f U) :
    ∃ (g : ContMDiffMap IM (modelWithCornersSelf ℝ F) M F ∞)
      (P : f.Homotopy ⟨g,g.contMDiff.continuous⟩),
      EqOn g f S ∧ (∀ z, P z ∈ ball c r) ∧
      ∀ (t : Icc (0 : ℝ) 1) (p : M), p ∈ S → P (t,p) = f p := by
  obtain ⟨g,hg,hEq,_⟩ := f.continuous.exists_contMDiff_approx_and_eqOn IM ⊤
    (ε := fun _ => r-r₀) continuous_const (fun _ => sub_pos.mpr hr) hS hU hSmooth
  have hfball (p : M) : f p ∈ ball c r := lt_trans (hf p) hr
  have hgball (p : M) : g p ∈ ball c r := by
    apply mem_ball.mpr
    have h := dist_triangle (g p) (f p) c
    have h₁ := hg p
    have h₂ := hf p
    linarith
  let P : f.Homotopy (⟨g,g.contMDiff.continuous⟩ : C(M,F)) :=
    { toFun := fun z => (1 - z.1.val) • f z.2 + z.1.val • g z.2
      continuous_toFun := ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (f.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (g.contMDiff.continuous.comp continuous_snd))
      map_zero_left := by intro p; simp
      map_one_left := by intro p; simp }
  refine ⟨g,P,hEq,?_,?_⟩
  · intro z
    exact (convex_ball c r) (hfball z.2) (hgball z.2) (sub_nonneg.mpr z.1.property.2)
      z.1.property.1 (sub_add_cancel 1 z.1.val)
  · intro t p hp
    change (1 - t.val) • f p + t.val • g p = f p
    rw [hEq hp,← add_smul,sub_add_cancel,one_smul]
#print axioms relative_coordinate_ball_smoothing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG08
