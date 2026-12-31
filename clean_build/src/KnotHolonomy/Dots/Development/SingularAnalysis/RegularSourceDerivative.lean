import KnotHolonomy.Dots.Development.SingularAnalysis.RegularLongitudeConnection
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeCoveredCartesianRows
import KnotHolonomy.Dots.Development.SphereIntegration.TubeCartesianExtension

/-! Genuine local smoothness of derivatives on the complete regular source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Family.KnotTubeMap
open SphereIntegration GaugeGeometry ManifoldConnections ReferenceConnection
open SU2HilbertTrace SU2OneForm
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Actual derivative evaluation is smooth on a genuine open source set. The
proof uses the native tangent map within that open set and proves derivative equality. -/
theorem source_mvfderiv_evaluation_contMDiffOn (s : Set Source) (hs : IsOpen s)
    (F : Source → V) (hF : ContMDiffOn sourceModel 𝓘(ℝ, V) ∞ F s) :
    ContMDiffOn sourceModel.tangent 𝓘(ℝ, V) ∞
      (fun z : TangentBundle sourceModel Source => mvfderiv sourceModel F z.proj z.2)
      ((fun z : TangentBundle sourceModel Source => z.proj) ⁻¹' s) := by
  have h := (contMDiff_snd_tangentBundle_modelSpace V 𝓘(ℝ,V) (n := ∞)).comp_contMDiffOn
    (hF.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hs.uniqueMDiffOn)
  apply h.congr
  intro z hz
  change mvfderiv sourceModel F z.proj z.2 = mvfderivWithin sourceModel F s z.proj z.2
  simp only [mvfderiv, mvfderivWithin, mfderivWithin_of_mem_nhds (hs.mem_nhds hz)]

/-- Genuine derivatives along the full smooth Cartesian frame remain smooth
up to and through the axis when the actual input extends smoothly there. -/
theorem source_frame_derivative_contMDiffOn (K : Representative) (s : Set Source) (hs : IsOpen s)
    (F : Source → V) (hF : ContMDiffOn sourceModel 𝓘(ℝ, V) ∞ F s) (i : Fin 3) :
    ContMDiffOn sourceModel 𝓘(ℝ, V) ∞
      (fun x => mvfderiv sourceModel F x (tubeCartesianSourceFrame K x i)) s :=
  (source_mvfderiv_evaluation_contMDiffOn s hs F hF).comp
    (tubeCartesianSourceFrame_contMDiff K i).contMDiffOn (fun _ hx => hx)

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
