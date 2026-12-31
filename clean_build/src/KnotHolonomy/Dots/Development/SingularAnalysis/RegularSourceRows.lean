import KnotHolonomy.Dots.Development.SingularAnalysis.RegularSourceDerivative

/-! Actual smooth full-source connection rows, with the true-speed frame and
unchanged physical Hilbert coefficients, extending through the normal axis. -/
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
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

/-- Genuine derivative along a full-source Cartesian vector for the constructed
longitudinal connection. -/
def regularSourceDerivative (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (F : Source → HilbertSU2) (x : Source) (i : Fin 3) : HilbertSU2 :=
  hilbertNativeAdjointConnection sourceModel (regularLongitudeMatrix beta)
    (regularLongitudeMatrix_su2 beta) F x (tubeCartesianSourceFrame K x i)

/-- Actual local smoothness follows from derivative regularity and the genuine
bounded adjoint action; no totalized derivative formula supplies regularity. -/
theorem regularSourceDerivative_contMDiffOn (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (s : Set Source) (hs : IsOpen s) (F : Source → HilbertSU2)
    (hF : ContMDiffOn sourceModel 𝓘(ℝ, HilbertSU2) ∞ F s) (i : Fin 3) :
    ContMDiffOn sourceModel 𝓘(ℝ, HilbertSU2) ∞ (fun x => regularSourceDerivative K beta F x i) s := by
  have hc := (tangentFormToSU2_evaluation_contMDiff sourceModel (regularLongitudeMatrix beta)
    (regularLongitudeMatrix_su2 beta) (regularLongitudeMatrix_contMDiff beta hbeta)).comp
      (tubeCartesianSourceFrame_contMDiff K i)
  have hFa := toActual.contDiff.contMDiff.comp_contMDiffOn hF
  have hbr := (su2BracketCLM.contDiff.comp_contMDiff hc).contMDiffOn.clm_apply hFa
  have hb := toActual.symm.contDiff.contMDiff.comp_contMDiffOn hbr
  simp only [regularSourceDerivative, hilbertNativeAdjointConnection_apply]
  apply (source_frame_derivative_contMDiffOn K s hs F hF i).add
  simpa only [Function.comp_def, adjoint_apply, su2BracketCLM_apply] using hb

/-- The literal full four source rows, using the constructed smooth connection. -/
def regularSourceRows (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (F : Source → RealForm) (x : Source) : RealForm :=
  cartesianRowVector (fun i j => regularSourceDerivative K beta (fun y => F y j) x i)

/-- A genuinely smooth local input produces genuinely smooth full source rows,
including the normal axis, in the unchanged Hilbert coefficient carrier. -/
theorem regularSourceRows_contMDiffOn (K : Representative)
    (beta : (s : Circle) → TangentSpace (𝓡 1) s →L[ℝ] ℝ)
    (hbeta : ContMDiff (𝓡 1).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => beta z.proj z.2))
    (s : Set Source) (hs : IsOpen s) (F : Source → RealForm)
    (hF : ContMDiffOn sourceModel 𝓘(ℝ, RealForm) ∞ F s) :
    ContMDiffOn sourceModel 𝓘(ℝ, RealForm) ∞ (regularSourceRows K beta F) s := by
  have hd (i : Fin 3) (j : Fin 4) := regularSourceDerivative_contMDiffOn K beta hbeta s hs
    (fun y => F y j) ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => HilbertSU2) j).contDiff.contMDiff.comp_contMDiffOn hF) i
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => HilbertSU2 )).symm.contDiff.contMDiff.comp_contMDiffOn
  apply contMDiffOn_pi_space.mpr
  intro j
  fin_cases j
  · exact ((hd 0 1).add (hd 1 2)).add (hd 2 3)
  · exact (hd 0 0).neg.add ((hd 1 3).sub (hd 2 2))
  · exact (hd 1 0).neg.add ((hd 2 1).sub (hd 0 3))
  · exact (hd 2 0).neg.add ((hd 0 2).sub (hd 1 1))

end KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
