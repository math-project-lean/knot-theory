import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import KnotHolonomy.ProofExecution20261113.OriginalOneConstantNearEachPointPreservesTheWholePhysicalDifferential

noncomputable section
open Set Filter Function Manifold
open scoped Classical _root_.Topology Manifold ContDiff
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open OriginalOneConstantNearEachPointPreservesTheWholePhysicalDifferential

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalDifferentialAlreadyForcesEveryOverlapConstant

universe u v

private theorem constant_near_center (f : Model 4 → ℝ) (a : Model 4)
    (h : ∀ᶠ z in 𝓝 a, DifferentiableAt ℝ f z ∧ fderiv ℝ f z = 0) :
    ∀ᶠ z in 𝓝 a, f z = f a := by
  change {z | DifferentiableAt ℝ f z ∧ fderiv ℝ f z = 0} ∈ 𝓝 a at h
  obtain ⟨U, hU, ho, ha⟩ := mem_nhds_iff.mp h
  have hpoint (z : Model 4) (hz : z ∈ U) :
      DifferentiableAt ℝ f z ∧ fderiv ℝ f z = 0 := hU hz
  have hd : DifferentiableOn ℝ f U :=
    fun z hz => (hpoint z hz).1.differentiableWithinAt
  have hz : U.EqOn (fderiv ℝ f) 0 := fun _ hw => (hpoint _ hw).2
  have hopen := ho.isOpen_inter_preimage_of_fderiv_eq_zero hd hz {f a}
  have hmem : a ∈ U ∩ f ⁻¹' {f a} := ⟨ha, rfl⟩
  filter_upwards [hopen.mem_nhds hmem] with z hzz
  exact hzz.2

private theorem constant_difference_in_chart
    {X : Type u} [TopologicalSpace X] [ChartedSpace (Model 4) X]
    [IsManifold (𝓡 4) ∞ X] (x : X) (f g : X → ℝ)
    (h : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) f y ∧
      MDifferentiableAt (𝓡 4) 𝓘(ℝ,ℝ) g y ∧
      mfderiv (𝓡 4) 𝓘(ℝ,ℝ) f y = mfderiv (𝓡 4) 𝓘(ℝ,ℝ) g y) :
    ∀ᶠ y in 𝓝 x, f y - g y = f x - g x := by
  let e := extChartAt (𝓡 4) x
  have hleft : e.symm (e x) = x := extChartAt_to_inv x
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have hc : ContinuousAt e.symm (e x) := continuousAt_extChartAt_symm x
    change Tendsto e.symm (𝓝 (e x)) (𝓝 (e.symm (e x))) at hc
    rwa [hleft] at hc
  have htarget : e.target ∈ 𝓝 (e x) := extChartAt_target_mem_nhds x
  let F : Model 4 → ℝ := f ∘ e.symm
  let G : Model 4 → ℝ := g ∘ e.symm
  have hzero : ∀ᶠ z in 𝓝 (e x),
      DifferentiableAt ℝ (F - G) z ∧ fderiv ℝ (F - G) z = 0 := by
    filter_upwards [htarget, ht.eventually h] with z hz hy
    obtain ⟨hf, hg, heq⟩ := hy
    have hi : MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 4) e.symm z :=
      (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 4) (x := x) hz).mdifferentiableAt
        (Filter.mem_of_superset (extChartAt_target_mem_nhds' (I := 𝓡 4) (x := x) hz)
          (extChartAt_target_subset_range x))
    have hF : DifferentiableAt ℝ F z := (hf.comp z hi).differentiableAt
    have hG : DifferentiableAt ℝ G z := (hg.comp z hi).differentiableAt
    have hm : mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ,ℝ) (f ∘ e.symm) z =
        mfderiv 𝓘(ℝ, Model 4) 𝓘(ℝ,ℝ) (g ∘ e.symm) z := by
      rw [mfderiv_comp z hf hi, mfderiv_comp z hg hi, heq]
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at hm
    have hfg : fderiv ℝ F z = fderiv ℝ G z := by
      apply ContinuousLinearMap.ext
      intro v
      exact DFunLike.congr_fun hm v
    refine ⟨hF.sub hG, ?_⟩
    rw [fderiv_sub hF hG, hfg, sub_self]
  have hc := constant_near_center (F - G) (e x) hzero
  have hforward : Tendsto e (𝓝 x) (𝓝 (e x)) := continuousAt_extChartAt x
  have hsource : e.source ∈ 𝓝 x := extChartAt_source_mem_nhds x
  filter_upwards [hsource, hforward.eventually hc] with y hy he
  change f (e.symm (e y)) - g (e.symm (e y)) =
    f (e.symm (e x)) - g (e.symm (e x)) at he
  rwa [e.left_inv hy, hleft] at he

theorem the_physical_differential_already_forces_every_overlap_constant :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      {ι : Type v} (O : ι → Set (Completion.Ambient disk)) (p : ι → P → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i (x : P), x.val ∈ O i →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (p i) x ∧
        mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (p i) x = α x) →
    ∃ F : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧
      ∀ x, mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F x = α x := by
  intro K disk ν omega S G P α ι O p ho hc hp
  refine one_constant_near_each_point_preserves_the_whole_physical_differential
    S α (ι := ι) O p ho hc ?_ hp
  intro i j x hi hj
  apply constant_difference_in_chart x (p i) (p j)
  have hv : ContinuousAt (fun y : P => y.val) x := continuous_subtype_val.continuousAt
  have hui : ∀ᶠ y in 𝓝 x, y.val ∈ O i := hv.preimage_mem_nhds ((ho i).mem_nhds hi)
  have huj : ∀ᶠ y in 𝓝 x, y.val ∈ O j := hv.preimage_mem_nhds ((ho j).mem_nhds hj)
  filter_upwards [hui, huj] with y hyi hyj
  obtain ⟨hfi, hdi⟩ := hp i y hyi
  obtain ⟨hfj, hdj⟩ := hp j y hyj
  exact ⟨hfi.mdifferentiableAt (by simp), hfj.mdifferentiableAt (by simp), hdi.trans hdj.symm⟩

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (α : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      {ι : Type v} (O : ι → Set (Completion.Ambient disk)) (p : ι → P → ℝ),
    (∀ i, IsOpen (O i)) → (∀ x, ∃ i, x ∈ O i) →
    (∀ i (x : P), x.val ∈ O i →
      ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (p i) x ∧
        mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (p i) x = α x) →
    ∃ F : P → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ F ∧
      ∀ x, mfderiv (𝓡 4) 𝓘(ℝ,ℝ) F x = α x := the_physical_differential_already_forces_every_overlap_constant.{u,v}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalDifferentialAlreadyForcesEveryOverlapConstant
