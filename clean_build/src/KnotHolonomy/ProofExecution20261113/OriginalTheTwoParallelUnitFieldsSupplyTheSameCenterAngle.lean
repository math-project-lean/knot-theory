import KnotHolonomy.ProofExecution20261113.OriginalOneBoundedConnectionDifferenceExtendsTheActualUnitLiftAtItsCenter
import KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitAxisLiftsNeedOnlyContinuityAtThePhysicalCenter

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option maxHeartbeats 45000000
set_option synthInstance.maxHeartbeats 1200000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff InnerProductSpace
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis
open ASDAdjoint
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open KnotHolonomy.ProofExecution20261113.OriginalOneBoundedConnectionDifferenceExtendsTheActualUnitLiftAtItsCenter
open KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitAxisLiftsNeedOnlyContinuityAtThePhysicalCenter
open private physical_center from
  KnotHolonomy.ProofExecution20261113.OriginalTheTwoUnitAxisLiftsNeedOnlyContinuityAtThePhysicalCenter

namespace KnotHolonomy.ProofExecution20261113.OriginalTheTwoParallelUnitFieldsSupplyTheSameCenterAngle

universe u

theorem the_two_parallel_unit_fields_supply_the_same_center_angle :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    0 < omega → omega < 1 / 2 →
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    ∀ (n j : CovariantTensor S.bundle 0) (a : CovariantTensor S.bundle 1),
    let T : ASDAdjoint.Section S.bundle := fun p => n p 0
    ASDAdjoint.SmoothSection S.bundle S.adjoint T →
    (∀ p, ‖T p‖ = 1) →
    (∀ p v, S.nativeAdjoint.val T p v +
      originalAdjointCommutator (S.bundle.Fiber p) (a p ![v]) (T p) = 0) →
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      (∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ OffAxisSource (G := W) ν C.chart, ∀ v : Model 4,
          ‖a (coverPoint ν C.chart ⟨z, hz⟩) ![coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖)) →
    (∀ p, ‖j p 0‖ = 1) →
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      ∃ J : Model 4 → AdjointModel, ContinuousAt J x ∧
        ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ OffAxisSource (G := W) ν C.chart,
          J z = C.fiberIsometry ⟨z, hz⟩ (j (coverPoint ν C.chart ⟨z, hz⟩) 0)) →
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let x := C.chart.symm (Completion.surfaceMap disk s)
      ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
        ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := W) ν C,
          let p := ASDAdjoint.coverPoint ν C ⟨z, hz⟩
          f z = ⟪n p 0, j p 0⟫_ℝ := by
  intro K disk ν omega S hG hpos hsmall W P n j a T hs hu hpar hbound hj hJ
  let _ := W.ambientCharts
  let _ := W.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  have hunit : ∀ p, ‖n p 0‖ = 1 ∧ ‖j p 0‖ = 1 :=
    fun p => ⟨hu p, hj p⟩
  have hlifts : ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      ∃ F J : Model 4 → AdjointModel, ContinuousAt F x ∧ ContinuousAt J x ∧
        (∀ᶠ z in 𝓝 x, ∀ hz : z ∈ OffAxisSource (G := W) ν C.chart,
          F z = C.fiberIsometry ⟨z, hz⟩ (n (coverPoint ν C.chart ⟨z, hz⟩) 0) ∧
          J z = C.fiberIsometry ⟨z, hz⟩ (j (coverPoint ν C.chart ⟨z, hz⟩) 0)) := by
    intro s C x
    have hx : x ∈ ASDGeometry.uniformizingSource W ν C.chart :=
      (physical_center S hG s).1
    obtain ⟨F, hc, hF, _⟩ :=
      one_bounded_connection_difference_extends_the_actual_unit_lift_at_its_center
        S hG n a hs hu hpar s x hx (hbound s)
    obtain ⟨J, hcJ, hread⟩ := hJ s
    refine ⟨F, J, hc, hcJ, ?_⟩
    filter_upwards [hF, hread] with z hz h
    intro hoff
    exact ⟨hz hoff, h hoff⟩
  exact (the_two_unit_axis_lifts_need_only_continuity_at_the_physical_center
    S hG hpos hsmall n j hunit hlifts).1

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    0 < omega → omega < 1 / 2 →
    let W := S.completion
    let P := ASDGeometry.Complement W
    letI := W.ambientCharts
    letI := W.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    ∀ (n j : CovariantTensor S.bundle 0) (a : CovariantTensor S.bundle 1),
    let T : ASDAdjoint.Section S.bundle := fun p => n p 0
    ASDAdjoint.SmoothSection S.bundle S.adjoint T →
    (∀ p, ‖T p‖ = 1) →
    (∀ p v, S.nativeAdjoint.val T p v +
      originalAdjointCommutator (S.bundle.Fiber p) (a p ![v]) (T p) = 0) →
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      (∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ OffAxisSource (G := W) ν C.chart, ∀ v : Model 4,
          ‖a (coverPoint ν C.chart ⟨z, hz⟩) ![coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖)) →
    (∀ p, ‖j p 0‖ = 1) →
    (∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      let x := C.chart.chart.symm (Completion.surfaceMap disk s)
      ∃ J : Model 4 → AdjointModel, ContinuousAt J x ∧
        ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ OffAxisSource (G := W) ν C.chart,
          J z = C.fiberIsometry ⟨z, hz⟩ (j (coverPoint ν C.chart ⟨z, hz⟩) 0)) →
    ∀ s : Completion.Surface disk,
      let C := (S.atlas.charts s).chart
      let x := C.chart.symm (Completion.surfaceMap disk s)
      ∃ f : Model 4 → ℝ, ContinuousAt f x ∧ (f x = 1 ∨ f x = -1) ∧
        ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ ASDAdjoint.OffAxisSource (G := W) ν C,
          let p := ASDAdjoint.coverPoint ν C ⟨z, hz⟩
          f z = ⟪n p 0, j p 0⟫_ℝ := the_two_parallel_unit_fields_supply_the_same_center_angle.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheTwoParallelUnitFieldsSupplyTheSameCenterAngle
