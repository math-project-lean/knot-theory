import KnotHolonomy.FullContracts20261013.ASDSectors
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 132000
set_option maxHeartbeats 1100000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option linter.style.haveILetI false

open Set Bundle Manifold
open scoped Topology ContDiff Manifold Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalTheStandardComplexLineHasItsGenuineSmoothDualAndSplit

section Dual

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
variable (L : NativeHermitianLine.{0} M)

/- Keep the line abstract here. In particular the total space of its dual
   carries the topology and atlas from the complex Hom construction. -/
private def singleAtlas : Prop :=
  ∀ (a b : Trivialization ℂ (π ℂ L.Fiber)),
    MemTrivializationAtlas a → MemTrivializationAtlas b → a = b

private theorem dual_atlas_unique (h : singleAtlas L)
    (e f : Trivialization DualModel (π DualModel L.DualFiber))
    [he : MemTrivializationAtlas e] [hf : MemTrivializationAtlas f] :
    e = f := by
  obtain ⟨_, ⟨a, b, ha, hb, rfl⟩, rfl⟩ := he.out
  obtain ⟨_, ⟨a', b', ha', hb', rfl⟩, rfl⟩ := hf.out
  obtain rfl := h a a' ha ha'
  obtain rfl := Bundle.Trivial.eq_trivialization M ℂ b
  obtain rfl := Bundle.Trivial.eq_trivialization M ℂ b'
  rfl

/- Restrict the scalar action on the linear map given by the chart.
   The domain of each functional is still the original complex line. -/
private theorem dual_chart_real
    (e : Trivialization DualModel (π DualModel L.DualFiber))
    [MemTrivializationAtlas e] : e.IsLinear ℝ := by
  letI : VectorBundle ℂ DualModel L.DualFiber :=
    Bundle.ContinuousLinearMap.vectorBundle
      (RingHom.id ℂ) ℂ L.Fiber ℂ (Bundle.Trivial M ℂ)
  refine ⟨fun q hq => ?_⟩
  exact ((e.linear ℂ hq).mk' _).isLinearMap_of_compatibleSMul ℝ

private theorem dual_transition (h : singleAtlas L)
    (e f : Trivialization DualModel (π DualModel L.DualFiber))
    [MemTrivializationAtlas e] [MemTrivializationAtlas f]
    [e.IsLinear ℝ] [f.IsLinear ℝ] (q : M) (hq : q ∈ e.baseSet ∩ f.baseSet) :
    (e.coordChangeL ℝ f q : DualModel →L[ℝ] DualModel) =
      ContinuousLinearMap.id ℝ DualModel := by
  have hef := dual_atlas_unique L h e f
  subst f
  apply ContinuousLinearMap.ext
  intro v
  change e.coordChangeL ℝ e q v = v
  rw [Trivialization.coordChangeL_apply e e hq]
  exact congrArg Prod.snd (e.apply_mk_symm hq.1 v)

private theorem dual_real_bundle (h : singleAtlas L) :
    VectorBundle ℝ DualModel L.DualFiber where
  trivialization_linear' e _ := dual_chart_real L e
  continuousOn_coordChange' e f _ _ := by
    letI : e.IsLinear ℝ := dual_chart_real L e
    letI : f.IsLinear ℝ := dual_chart_real L f
    refine (continuous_const (y := ContinuousLinearMap.id ℝ DualModel)).continuousOn.congr ?_
    exact fun q hq => dual_transition L h e f q hq

private theorem dual_smooth_bundle (h : singleAtlas L)
    [VectorBundle ℝ DualModel L.DualFiber] :
    ContMDiffVectorBundle ∞ DualModel L.DualFiber (𝓡 4) where
  contMDiffOn_coordChangeL e f _ _ := by
    refine ContMDiffOn.congr (f := fun _ : M => ContinuousLinearMap.id ℝ DualModel)
      contMDiffOn_const ?_
    exact fun q hq => dual_transition L h e f q hq

private theorem regularity [IsManifold (𝓡 4) ∞ M] (h : singleAtlas L) :
    L.SplitRegularity := by
  letI : VectorBundle ℝ DualModel L.DualFiber := dual_real_bundle L h
  letI : ContMDiffVectorBundle ∞ DualModel L.DualFiber (𝓡 4) := dual_smooth_bundle L h
  refine ⟨VectorBundle.prod ℝ ℂ L.Fiber DualModel L.DualFiber, ?_⟩
  exact Bundle.Prod.contMDiffVectorBundle ℂ L.Fiber DualModel L.DualFiber

end Dual

private theorem norm_square_smooth (M : Type) [TopologicalSpace M]
    [ChartedSpace (Model 4) M] :
    ContMDiff ((𝓡 4).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
      (fun p : TotalSpace ℂ (Bundle.Trivial M ℂ) => ‖p.snd‖ ^ 2) := by
  letI : MemTrivializationAtlas (Bundle.Trivial.trivialization M ℂ) := ⟨rfl⟩
  have hi : ContMDiff ((𝓡 4).prod 𝓘(ℝ, ℂ)) ((𝓡 4).prod 𝓘(ℝ, ℂ)) ∞
      (id : TotalSpace ℂ (Bundle.Trivial M ℂ) → _) := contMDiff_id
  have hs : ∀ p : TotalSpace ℂ (Bundle.Trivial M ℂ),
      id p ∈ (Bundle.Trivial.trivialization M ℂ).source := fun p => mem_univ p.proj
  rw [(Bundle.Trivial.trivialization M ℂ).contMDiff_iff hs] at hi
  have h₂ : ContMDiff ((𝓡 4).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun p : TotalSpace ℂ (Bundle.Trivial M ℂ) => p.snd) := hi.2
  exact (contDiff_norm_sq ℂ).comp_contMDiff h₂

theorem the_standard_complex_line_has_its_genuine_smooth_dual_and_split :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Model 4) M]
      [IsManifold (𝓡 4) ∞ M],
      ∃ h : ContMDiff ((𝓡 4).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
          (fun p : TotalSpace ℂ (Bundle.Trivial M ℂ) => ‖p.snd‖ ^ 2),
        let L : NativeHermitianLine.{0} M :=
          { Fiber := Bundle.Trivial M ℂ, normSquare_smooth := h }
        Nonempty L.SplitRegularity := by
  intro M _ _ _
  have h := norm_square_smooth M
  let L : NativeHermitianLine.{0} M :=
    { Fiber := Bundle.Trivial M ℂ, normSquare_smooth := h }
  refine ⟨h, ⟨regularity L ?_⟩⟩
  intro e f he hf
  exact (Bundle.Trivial.eq_trivialization M ℂ e (i := he)).trans
    (Bundle.Trivial.eq_trivialization M ℂ f (i := hf)).symm

private theorem checkedExpected :
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Model 4) M]
      [IsManifold (𝓡 4) ∞ M],
      ∃ h : ContMDiff ((𝓡 4).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞
          (fun p : TotalSpace ℂ (Bundle.Trivial M ℂ) => ‖p.snd‖ ^ 2),
        let L : NativeHermitianLine.{0} M :=
          { Fiber := Bundle.Trivial M ℂ, normSquare_smooth := h }
        Nonempty L.SplitRegularity := the_standard_complex_line_has_its_genuine_smooth_dual_and_split

end KnotHolonomy.ProofExecution20261113.OriginalTheStandardComplexLineHasItsGenuineSmoothDualAndSplit
