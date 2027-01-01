import KnotHolonomy.ContractRevision20261109.SourceActualCapMetricCalculus

/-! Inverse-chart vector tests for the actual positive smooth metric construction.
Separate within-derivative composition from its equality to the full derivative. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Manifold Filter Function Set
open scoped Manifold ContDiff Topology
namespace KnotHolonomy.ContractRevision20261109.SourceActualCapChartMetric
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]

def chartVectorSection (w : Model n) (z : Model n) : TangentBundle 𝓘(ℝ,Model n) (Model n) :=
  ⟨z,(NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w⟩

theorem chartVectorSection_smooth (w : Model n) :
    ContMDiff 𝓘(ℝ,Model n) 𝓘(ℝ,Model n).tangent ∞ (chartVectorSection w) :=
  contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const

def chartWithinVector (a : M) (w : Model n) : Model n → TangentBundle (𝓡 n) M :=
  tangentMapWithin 𝓘(ℝ,Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm
    (extChartAt (𝓡 n) a).target ∘ chartVectorSection w

theorem chartWithinVector_smooth (a : M) (w : Model n) :
    ContMDiffOn 𝓘(ℝ,Model n) (𝓡 n).tangent ∞ (chartWithinVector a w)
      (extChartAt (𝓡 n) a).target := by
  have hf := contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) a
  have hs := isOpen_extChartAt_target (I := 𝓡 n) a
  have hT := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hs.uniqueMDiffOn
  have hV := (chartVectorSection_smooth w).contMDiffOn
    (s := (extChartAt (𝓡 n) a).target)
  have hmap : MapsTo (chartVectorSection w) (extChartAt (𝓡 n) a).target
      {u : TangentBundle 𝓘(ℝ,Model n) (Model n) |
        u.proj ∈ (extChartAt (𝓡 n) a).target} := fun _ hz => hz
  exact ContMDiffOn.comp (I := 𝓘(ℝ,Model n)) (I' := 𝓘(ℝ,Model n).tangent)
    (I'' := (𝓡 n).tangent) hT hV hmap

def chartFullVector (a : M) (w : Model n) : Model n → TangentBundle (𝓡 n) M :=
  tangentMap 𝓘(ℝ,Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm ∘ chartVectorSection w

theorem chartWithinVector_eq (a : M) (w : Model n) (z : Model n)
    (hz : z∈(extChartAt (𝓡 n) a).target) :
    chartWithinVector a w z = chartFullVector a w z := by
  have hs := isOpen_extChartAt_target (I := 𝓡 n) a
  have hf := contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) a
  have hfx := (hf z hz).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt (hs.mem_nhds hz)
  exact tangentMapWithin_eq_tangentMap (hs.uniqueMDiffOn z hz) hfx

theorem chartFullVector_smooth (a : M) (w : Model n) :
    ContMDiffOn 𝓘(ℝ,Model n) (𝓡 n).tangent ∞ (chartFullVector a w)
      (extChartAt (𝓡 n) a).target :=
  (chartWithinVector_smooth a w).congr (fun z hz => (chartWithinVector_eq a w z hz).symm)

theorem chartVector_smooth (a : M) (w : Model n) :
    ContMDiffOn 𝓘(ℝ,Model n) (𝓡 n).tangent ∞
      (fun z : Model n => (⟨(extChartAt (𝓡 n) a).symm z,
        mfderiv 𝓘(ℝ,Model n) (𝓡 n) (extChartAt (𝓡 n) a).symm z
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)⟩ : TangentBundle (𝓡 n) M))
      (extChartAt (𝓡 n) a).target :=
  chartFullVector_smooth a w

#print axioms chartWithinVector_smooth
#print axioms chartWithinVector_eq
#print axioms chartVector_smooth
end KnotHolonomy.ContractRevision20261109.SourceActualCapChartMetric
