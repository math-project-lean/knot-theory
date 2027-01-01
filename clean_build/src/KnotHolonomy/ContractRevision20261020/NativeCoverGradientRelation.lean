import KnotHolonomy.ContractRevision20261020.NativeCoverCoordinateDifferential
import KnotHolonomy.ContractRevision20261020.NativeCoverDirectionAlgebra
import KnotHolonomy.ContractRevision20261020.NativeOrbifoldLiftRegularity
import KnotHolonomy.ContractRevision20261020.NativeAdjointCartanCurvature

/-! The gradient relation used in cover Cartan calculus is proved from
the ORIGINAL CoverConnectionCondition, actual coverTangent, and one common
native chart. Every lifted derivative belongs to the same Dref and T. -/
noncomputable section
open Set Function Bundle Manifold Filter
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeCoverGradientRelation
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open NativeOrbifoldBaseDifferential NativeCoverCoordinateDifferential NativeCovariantCalculus
open NativeCoverCoefficientCurvature NativeCoverCartanCalculus NativeCoverDirectionAlgebra
open NativeAdjointCartanCurvature NativeOrbifoldLiftRegularity
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
  (C : OrbifoldChart E ν omega) (J : ASDAdjoint.Geometry E)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val)
  (B : CoverCoefficients)
  (hB : CoverConnectionCondition E C J Aref.val.val Dref B)

include hB

theorem coverDirection_localLift (T : Section E) (hT : SmoothSection E J T)
    (z : OffAxisSource (G := G) ν C.chart) (v : Model 4) :
    coverDirection B (localLift E C T) v z.val =
      C.fiberIsometry z (Dref.val T (coverPoint ν C.chart z) (coverTangent ν C.chart z v)) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  have h := hB.2.2 T hT z v
  rw [fderivWithin_of_isOpen C.offAxis_open z.property] at h
  exact h

theorem coverDirection_localLift_coordinate_sum (T : Section E) (hT : SmoothSection E J T)
    (a : ASDGeometry.Complement G)
    (X : Fin 4 → ASDConfiguration.VectorField (G := G))
    (z : OffAxisSource (G := G) ν C.chart)
    (hz : by
      letI := G.ambientCharts; letI := G.ambientManifold
      exact coverPoint ν C.chart z ∈ (extChartAt (𝓡 4) a).source)
    (hX : by
      letI := G.ambientCharts; letI := G.ambientManifold
      exact ∀ i, X i (coverPoint ν C.chart z) = nativeFixedChartField a i (coverPoint ν C.chart z))
    (v : Model 4) :
    coverDirection B (localLift E C T) v z.val =
      ∑ i : Fin 4, (fderiv ℝ (coverCoordinates E C a) z.val v) i •
        localLift E C (fun q => Dref.val T q (X i q)) z.val := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  rw [coverDirection_localLift E C J Aref Dref B hB T hT z v,
    coverTangent_eq_coordinate_sum E C a z hz v, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_smul, ← hX i]
  simp only [localLift, dif_pos z.property]

/-- The common germ relation is obtained from one genuine global family
agreeing with the one native chart. No independent coordinate witnesses
are selected for different derivatives. -/
theorem coverDirection_localLift_gradient_germ (T : Section E) (hT : SmoothSection E J T)
    (z₀ : OffAxisSource (G := G) ν C.chart)
    (X : Fin 4 → ASDConfiguration.VectorField (G := G))
    (hX : by
      letI := G.ambientCharts; letI := G.ambientManifold
      exact ∀ᶠ q in 𝓝 (coverPoint ν C.chart z₀), ∀ i,
        X i q = nativeFixedChartField (coverPoint ν C.chart z₀) i q)
    (v : Model 4) :
    coverDirection B (localLift E C T) v =ᶠ[𝓝 z₀.val]
      (fun z => ∑ i : Fin 4,
        gradientCoefficient (coverCoordinates E C (coverPoint ν C.chart z₀)) v i z •
          localLift E C (fun q => Dref.val T q (X i q)) z) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  let a := coverPoint ν C.chart z₀
  have hbase : Tendsto (coverBaseExtension E C a) (𝓝 z₀.val) (𝓝 a) := by
    have hc := (coverBaseExtension_contMDiffAt E C a z₀).continuousAt
    change Tendsto (coverBaseExtension E C a) (𝓝 z₀.val)
      (𝓝 (coverBaseExtension E C a z₀.val)) at hc
    rw [coverBaseExtension_apply E C a z₀] at hc
    exact hc
  have hcoords := hbase.eventually (hX.and (extChartAt_source_mem_nhds (I := 𝓡 4) a))
  filter_upwards [C.offAxis_open.mem_nhds z₀.property, hcoords] with z hz hzc
  let zz : OffAxisSource (G := G) ν C.chart := ⟨z,hz⟩
  have heq : coverBaseExtension E C a z = coverPoint ν C.chart zz :=
    coverBaseExtension_apply E C a zz
  have hzchart : coverPoint ν C.chart zz ∈ (extChartAt (𝓡 4) a).source := by
    rw [← heq]
    exact hzc.2
  have hXz : ∀ i, X i (coverPoint ν C.chart zz) = nativeFixedChartField a i (coverPoint ν C.chart zz) := by
    have h := hzc.1
    change ∀ i, X i (coverBaseExtension E C a z) =
      nativeFixedChartField a i (coverBaseExtension E C a z) at h
    rw [heq] at h
    exact h
  exact coverDirection_localLift_coordinate_sum E C J Aref Dref B hB T hT a X zz hzchart hXz v

#print axioms coverDirection_localLift_gradient_germ

end KnotHolonomy.ContractRevision20261020.NativeCoverGradientRelation
