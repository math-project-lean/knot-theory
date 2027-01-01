import P026OrdinaryCovariantReadback

/-! A single actual ambient chart supplies both directional derivatives
of the original ordinary connection. This identifies the Euclidean Cartan
calculation with the same original manifold tangent vectors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OrdinaryCurvature
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ContractRevision20261020
open NativeCovariantCalculus NativeGlobalChartFields NativeCoverDirectionAlgebra NativeCoverCartanCalculus
open P026Ordinary P026Connection
open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (β : ℝ) (q : capAttachmentOriginalPiece x d S.completion)
  (v : (retained949RegularChart x d n S q).domain)

def actualCoordinates (a : Complement S.completion) : Model 4 → Model 4 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact (extChartAt (𝓡 4) a) ∘ ordinaryPoint x d S q v

theorem actualCoordinates_contDiffAt (a : Complement S.completion)
    (z : Model 4) (hz : z ∈ ordinarySource x d S β q v) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ordinaryPoint x d S q v z ∈ (extChartAt (𝓡 4) a).source →
    ContDiffAt ℝ ∞ (actualCoordinates x d S q v a) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hza
  have hchart : ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4) ∞ (extChartAt (𝓡 4) a)
      (ordinaryPoint x d S q v z) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hza)
  exact (hchart.comp z (ordinaryPoint_contMDiffAt x d S β q v z hz)).contDiffAt

theorem actualCoordinates_fderiv (a : Complement S.completion)
    (z : Model 4) (hz : z ∈ ordinarySource x d S β q v) (w : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ordinaryPoint x d S q v z ∈ (extChartAt (𝓡 4) a).source →
    fderiv ℝ (actualCoordinates x d S q v a) z w =
      mvfderiv (𝓡 4) (extChartAt (𝓡 4) a) (ordinaryPoint x d S q v z)
        (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z w) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hza
  have hc : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Model 4) (extChartAt (𝓡 4) a)
      (ordinaryPoint x d S q v z) :=
    (contMDiffAt_extChartAt' (n := ∞)
      (by simpa only [extChartAt_source] using hza)).mdifferentiableAt (by simp)
  have hP := (ordinaryPoint_contMDiffAt x d S β q v z hz).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply z hc hP
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w)
  change mvfderiv 𝓘(ℝ, Model 4) (actualCoordinates x d S q v a) z
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm w) = _ at h
  rw [mvfderiv_eq_fderiv] at h
  exact h

theorem actualTangent_coordinate_sum (a : Complement S.completion)
    (z : Model 4) (hz : z ∈ ordinarySource x d S β q v) (w : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ordinaryPoint x d S q v z ∈ (extChartAt (𝓡 4) a).source →
    mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z w =
      ∑ i : Fin 4, (fderiv ℝ (actualCoordinates x d S q v a) z w) i •
        nativeFixedChartField a i (ordinaryPoint x d S q v z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro hza
  rw [actualCoordinates_fderiv x d S β q v a z hz w hza]
  exact tangent_eq_sum_fixedChartFields a (ordinaryPoint x d S q v z) hza
    (mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q v) z w)

theorem actualDirection_coordinate_sum (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T) (a : Complement S.completion)
    (X : Fin 4 → ASDConfiguration.VectorField (G := S.completion))
    (z : Model 4) (hz : z ∈ ordinarySource x d S β q v) (w : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ordinaryPoint x d S q v z ∈ (extChartAt (𝓡 4) a).source →
    (∀ i, X i (ordinaryPoint x d S q v z) =
      nativeFixedChartField a i (ordinaryPoint x d S q v z)) →
    coverDirection (actualCoefficients x d S β q v) (actualOrdinaryLift x d S q v T) w z =
      ∑ i : Fin 4, (fderiv ℝ (actualCoordinates x d S q v a) z w) i •
        actualOrdinaryLift x d S q v (fun p => S.nativeAdjoint.val T p (X i p)) z := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hza hX
  change localDerivative _ _ z w = _
  rw [actualOrdinaryDirection_original x d S β q v T hT z hz w,
    actualTangent_coordinate_sum x d S β q v a z hz w hza, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, ← hX i]
  rfl

theorem actualDirection_gradient_germ (T : Section S.bundle)
    (hT : SmoothSection S.bundle S.adjoint T)
    (z₀ : Model 4) (hz₀ : z₀ ∈ ordinarySource x d S β q v)
    (X : Fin 4 → ASDConfiguration.VectorField (G := S.completion)) (w : Model 4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    (∀ᶠ p in 𝓝 (ordinaryPoint x d S q v z₀), ∀ i,
      X i p = nativeFixedChartField (ordinaryPoint x d S q v z₀) i p) →
    coverDirection (actualCoefficients x d S β q v) (actualOrdinaryLift x d S q v T) w =ᶠ[𝓝 z₀]
      (fun z => ∑ i : Fin 4,
        gradientCoefficient (actualCoordinates x d S q v (ordinaryPoint x d S q v z₀)) w i z •
          actualOrdinaryLift x d S q v (fun p => S.nativeAdjoint.val T p (X i p)) z) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  intro hX
  let a := ordinaryPoint x d S q v z₀
  have hP := (ordinaryPoint_contMDiffAt x d S β q v z₀ hz₀).continuousAt
  have hcoords := hP.eventually (hX.and (extChartAt_source_mem_nhds (I := 𝓡 4) a))
  filter_upwards [(ordinarySource x d S β q v).isOpen.mem_nhds hz₀, hcoords] with z hz hzc
  exact actualDirection_coordinate_sum x d S β q v T hT a X z hz w hzc.2 hzc.1

#print axioms actualTangent_coordinate_sum
#print axioms actualDirection_gradient_germ
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026OrdinaryCurvature
