import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

namespace KnotHolonomy.ProofExecution20261113.OriginalComplementCurvatureIsContinuousAlongAllSmoothNativeVectorFields

universe u

theorem the_same_full_complement_curvature_is_continuous_on_every_pair_of_native_smooth_tangent_sections :
  ∀ (K : Representative) (A : SmoothConnection K)
    (X Y : ∀ p : Complement K, TangentSpace (𝓡 3) p),
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun p : Complement K =>
      (⟨p, X p⟩ : TangentBundle (𝓡 3) (Complement K))) →
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun p : Complement K =>
      (⟨p, Y p⟩ : TangentBundle (𝓡 3) (Complement K))) →
    Continuous (fun p => complementCurvature K A.val p (X p) (Y p)) := by
  intro K A X Y hX hY
  apply continuous_iff_continuousAt.mpr
  intro p
  let e := extChartAt (𝓡 3) p
  let s := e.source
  have hs : IsOpen s := isOpen_extChartAt_source p
  have hp : p ∈ s := mem_extChartAt_source p
  have he : ContMDiffOn (𝓡 3) 𝓘(ℝ, ComplementCoordinates) ∞ e s := by
    change ContMDiffOn (𝓡 3) 𝓘(ℝ, ComplementCoordinates) ∞
      (extChartAt (𝓡 3) p) (extChartAt (𝓡 3) p).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt
  have hvel (Z : ∀ q : Complement K, TangentSpace (𝓡 3) q)
      (hZ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun q : Complement K =>
        (⟨q, Z q⟩ : TangentBundle (𝓡 3) (Complement K)))) :
      ContinuousAt (fun q => chartVelocity K p q (Z q)) p := by
    have hT := (contMDiff_snd_tangentBundle_modelSpace ComplementCoordinates
      𝓘(ℝ, ComplementCoordinates) (n := ∞)).comp_contMDiffOn
      (he.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hs.uniqueMDiffOn)
    have hTZ := hT.comp hZ.contMDiffOn (fun q hq => hq)
    have hv : ContMDiffOn (𝓡 3) 𝓘(ℝ, ComplementCoordinates) ∞
        (fun q => chartVelocity K p q (Z q)) s := by
      apply hTZ.congr
      intro q hq
      change mvfderiv (𝓡 3) e q (Z q) = mvfderivWithin (𝓡 3) e s q (Z q)
      simp only [mvfderiv, mvfderivWithin, mfderivWithin_of_mem_nhds (hs.mem_nhds hq)]
    exact (hv.continuousOn p hp).continuousAt (hs.mem_nhds hp)
  have hx := hvel X hX
  have hy := hvel Y hY
  have hec : ContinuousAt e p := (he.continuousOn p hp).continuousAt (hs.mem_nhds hp)
  let B := complementChartForm K A.val p
  have hB := complementChartForm_contDiffAt K A.val A.property.2 p (e.map_source hp)
  set_option backward.isDefEq.respectTransparency false in
  first
  | have hf := hB.continuousAt.comp hec
    have hd := (hB.fderiv_right (m := ∞) (by simp)).continuousAt.comp hec
    have hfx := hf.clm_apply hx
    have hfy := hf.clm_apply hy
    have hc : ContinuousAt (fun q => matrixFormCurvature B (e q)
        (chartVelocity K p q (X q)) (chartVelocity K p q (Y q))) p := by
      unfold matrixFormCurvature
      exact (((hd.clm_apply hx).clm_apply hy).sub ((hd.clm_apply hy).clm_apply hx)).add
        ((hfx.mul hfy).sub (hfy.mul hfx))
    have heq : (fun q => matrixFormCurvature B (e q)
        (chartVelocity K p q (X q)) (chartVelocity K p q (Y q))) =ᶠ[𝓝 p]
        (fun q => complementCurvature K A.val q (X q) (Y q)) := by
      filter_upwards [hs.mem_nhds hp] with q hq
      exact (complementCurvature_in_chart K A.val A.property.2 p q hq (X q) (Y q)).symm
    have hpoint := complementCurvature_in_chart K A.val A.property.2 p p hp (X p) (Y p)
    change Tendsto (fun q => complementCurvature K A.val q (X q) (Y q)) (𝓝 p)
      (𝓝 (complementCurvature K A.val p (X p) (Y p)))
    rw [hpoint]
    exact hc.tendsto.congr' heq

end KnotHolonomy.ProofExecution20261113.OriginalComplementCurvatureIsContinuousAlongAllSmoothNativeVectorFields

