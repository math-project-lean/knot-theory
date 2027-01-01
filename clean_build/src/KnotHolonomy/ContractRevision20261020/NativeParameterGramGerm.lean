import KnotHolonomy.ContractRevision20261020.NativeRiemannianParameterGram

/-! Locality of the SAME actual parameter Gram matrix. The proof uses
the genuine fixed-chart coordinate formula, so dependent tangent spaces
are not silently identified at unequal physical points. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold Matrix

namespace KnotHolonomy.ContractRevision20261020.NativeParameterGramGerm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open NativeRiemannianParameterGram

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem nativeActualParameterGram_germ_congr (g : ASDGeometry.Metric G)
    (f h : Model 4 → ASDGeometry.Complement G) (z : Model 4)
    (hf : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) f z)
    (hh : MDifferentiableAt 𝓘(ℝ,Model 4) (𝓡 4) h z)
    (he : f =ᶠ[𝓝 z] h) :
    actualParameterGram G g f z = actualParameterGram G g h z := by
  let a := f z
  have hfa : f z ∈ (extChartAt (𝓡 4) a).source := mem_extChartAt_source a
  have hha : h z ∈ (extChartAt (𝓡 4) a).source := by
    rw [← he.self_of_nhds]
    exact hfa
  have hc : (extChartAt (𝓡 4) a) ∘ f =ᶠ[𝓝 z] (extChartAt (𝓡 4) a) ∘ h :=
    he.fun_comp (extChartAt (𝓡 4) a)
  have hm : actualParameterCoordinateMatrix G a f z = actualParameterCoordinateMatrix G a h z := by
    unfold actualParameterCoordinateMatrix
    rw [hc.fderiv_eq]
  rw [actualParameterGram_congruence G g a f z hf hfa,
    actualParameterGram_congruence G g a h z hh hha,hm,he.self_of_nhds]

end KnotHolonomy.ContractRevision20261020.NativeParameterGramGerm
