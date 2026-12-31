import KnotHolonomy.ProofExecution20261113.OriginalAllBoundedRegularDerivativesGiveOneContinuousAxisRead
import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula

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
open KnotHolonomy.ProofExecution20261113.OriginalAllBoundedRegularDerivativesGiveOneContinuousAxisRead
open private cover_local_lift_smooth cover_bracket from
  KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula

namespace KnotHolonomy.ProofExecution20261113.OriginalOneBoundedConnectionDifferenceExtendsTheActualUnitLiftAtItsCenter

universe u

/-- Both coefficient terms act on the very same unit vector. -/
private theorem derivative_estimate
    (B : Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel)
    (v : Model 4) (u b w : AdjointModel) (M L : ℝ)
    (hB : ‖B‖ ≤ M) (hb : ‖b‖ ≤ L * ‖v‖) (hu : ‖u‖ = 1)
    (he : w + B v u + originalModelCommutatorBilinear b u = 0) :
    ‖w‖ ≤ (M + ‖originalModelCommutatorBilinear‖ * L) * ‖v‖ := by
  have hconn : ‖B v u‖ ≤ M * ‖v‖ := by
    calc
      ‖B v u‖ ≤ ‖B v‖ * ‖u‖ := (B v).le_opNorm u
      _ = ‖B v‖ := by rw [hu, mul_one]
      _ ≤ ‖B‖ * ‖v‖ := B.le_opNorm v
      _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg v)
  let br := originalModelCommutatorBilinear
  have hcomm : ‖br b u‖ ≤ ‖br‖ * L * ‖v‖ := by
    calc
      ‖br b u‖ ≤ ‖br b‖ * ‖u‖ := (br b).le_opNorm u
      _ = ‖br b‖ := by rw [hu, mul_one]
      _ ≤ ‖br‖ * ‖b‖ := br.le_opNorm b
      _ ≤ ‖br‖ * (L * ‖v‖) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg br)
      _ = ‖br‖ * L * ‖v‖ := (mul_assoc _ _ _).symm
  have hw : w = -(B v u + br b u) :=
    eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans he)
  calc
    ‖w‖ = ‖B v u + br b u‖ := by rw [hw, norm_neg]
    _ ≤ ‖B v u‖ + ‖br b u‖ := norm_add_le _ _
    _ ≤ M * ‖v‖ + ‖br‖ * L * ‖v‖ := add_le_add hconn hcomm
    _ = _ := (add_mul M (‖br‖ * L) ‖v‖).symm

/-- Shrink inside the actual source before restricting to the complement.
The bound on the reference coefficient is available even at the center. -/
private theorem choose_ball
    (U : Set (Model 4)) (hU : IsOpen U)
    (B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel)
    (hB : ContDiffOn ℝ ∞ B U)
    (x : Model 4) (hx : x ∈ U)
    (P : Model 4 → Prop) (hp : ∀ᶠ z in 𝓝 x, P z) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ U ∧
      ∀ z ∈ Metric.ball x r, ‖B z‖ ≤ ‖B x‖ + 1 ∧ P z := by
  have hc : ContinuousAt B x :=
    hB.continuousOn.continuousAt (hU.mem_nhds hx)
  have hlt : ‖B x‖ < ‖B x‖ + 1 := lt_add_one _
  have hnear : ∀ᶠ z in 𝓝 x, ‖B z‖ < ‖B x‖ + 1 :=
    hc.norm.tendsto.eventually (gt_mem_nhds hlt)
  have hall : ∀ᶠ z in 𝓝 x, z ∈ U ∧ ‖B z‖ ≤ ‖B x‖ + 1 ∧ P z := by
    filter_upwards [hU.mem_nhds hx, hnear, hp] with z hz h hzP
    exact ⟨hz, h.le, hzP⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨r, hr, fun _ hz => (hball hz).1, fun _ hz => (hball hz).2⟩

/-- A direction-dependent perturbation is only evaluated off the axis.
No value of the perturbation on the axis is needed. -/
private theorem extend_lift
    {K : Representative} {disk : ImmersedDisk K} {W : Completion.Geometry disk}
    (ν : ℕ) (C : ASDGeometry.AdaptedNormalChart W)
    (hopen : IsOpen (OffAxisSource (G := W) ν C))
    (x : Model 4) (r : ℝ) (hr : 0 < r)
    (hsub : Metric.ball x r ⊆ ASDGeometry.uniformizingSource W ν C)
    (f : Model 4 → AdjointModel)
    (hf : ContDiffOn ℝ ∞ f (OffAxisSource (G := W) ν C))
    (hu : ∀ z ∈ OffAxisSource (G := W) ν C, ‖f z‖ = 1)
    (B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel)
    (L : ℝ) (hL : 0 ≤ L)
    (hcoeff : ∀ z ∈ Metric.ball x r, ‖B z‖ ≤ ‖B x‖ + 1)
    (heq : ∀ z ∈ Metric.ball x r, z ∈ OffAxisSource (G := W) ν C →
      ∀ v : Model 4, ∃ b : AdjointModel, ‖b‖ ≤ L * ‖v‖ ∧
        fderiv ℝ f z v + B z v (f z) + originalModelCommutatorBilinear b (f z) = 0) :
    ∃ F : Model 4 → AdjointModel, ContinuousAt F x ∧
      (∀ᶠ z in 𝓝 x, z ∈ OffAxisSource (G := W) ν C → F z = f z) ∧
      ∃ D : ℝ, 0 ≤ D ∧
        ∀ z ∈ Metric.ball x r, ∀ y ∈ Metric.ball x r,
          ‖F z - F y‖ ≤ D * ‖z - y‖ := by
  let O := Metric.ball x r
  let V := O ∩ OffAxisSource (G := W) ν C
  let D := ‖B x‖ + 1 + ‖originalModelCommutatorBilinear‖ * L
  have hD : 0 ≤ D :=
    add_nonneg (add_nonneg (norm_nonneg (B x)) zero_le_one)
      (mul_nonneg (norm_nonneg originalModelCommutatorBilinear) hL)
  have hd : ∀ z ∈ V, DifferentiableAt ℝ f z := by
    intro z hz
    exact ((hf z hz.2).contDiffAt (hopen.mem_nhds hz.2)).differentiableAt (by simp)
  have hder : ∀ z ∈ V, ∀ v : Model 4, ‖fderiv ℝ f z v‖ ≤ D * ‖v‖ := by
    intro z hz v
    obtain ⟨b, hb, he⟩ := heq z hz.1 hz.2 v
    exact derivative_estimate (B z) v (f z) b (fderiv ℝ f z v)
      (‖B x‖ + 1) L (hcoeff z hz.1) hb (hu z hz.2) he
  have hread := all_bounded_regular_derivatives_give_one_continuous_axis_read
    ν C O Metric.isOpen_ball (convex_ball x r) hsub
  obtain ⟨F, hF, _, hLip, hc, _⟩ := hread.1 f D hD hd hder
  refine ⟨F, hc x (Metric.mem_ball_self hr), ?_, D, hD, ?_⟩
  · filter_upwards [Metric.ball_mem_nhds x hr] with z hz
    intro hoff
    exact hF ⟨hz, hoff⟩
  · intro z hz y hy
    exact hLip y (subset_closure hy) z (subset_closure hz)

theorem one_bounded_connection_difference_extends_the_actual_unit_lift_at_its_center :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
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
    ∀ (n : CovariantTensor S.bundle 0) (a : CovariantTensor S.bundle 1),
    let T : ASDAdjoint.Section S.bundle := fun p => n p 0
    ASDAdjoint.SmoothSection S.bundle S.adjoint T →
    (∀ p, ‖T p‖ = 1) →
    (∀ p v, S.nativeAdjoint.val T p v +
      originalAdjointCommutator (S.bundle.Fiber p) (a p ![v]) (T p) = 0) →
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      ∀ x ∈ ASDGeometry.uniformizingSource W ν C.chart,
      (∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ OffAxisSource (G := W) ν C.chart, ∀ v : Model 4,
          ‖a (coverPoint ν C.chart ⟨z, hz⟩) ![coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖) →
      ∃ F : Model 4 → AdjointModel, ContinuousAt F x ∧
        (∀ᶠ z in 𝓝 x, ∀ hz : z ∈ OffAxisSource (G := W) ν C.chart,
          F z = C.fiberIsometry ⟨z, hz⟩ (n (coverPoint ν C.chart ⟨z, hz⟩) 0)) ∧
        ∃ r D : ℝ, 0 < r ∧ 0 ≤ D ∧
          ∀ z ∈ Metric.ball x r, ∀ y ∈ Metric.ball x r,
            ‖F z - F y‖ ≤ D * ‖z - y‖ := by
  intro K disk ν omega S hG W P n a T hs hu hpar s C x hx hbound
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
  obtain ⟨L, hL, hnear⟩ := hbound
  obtain ⟨B, hB⟩ := hG.coverConnection s
  let U := ASDGeometry.uniformizingSource W ν C.chart
  let V := OffAxisSource (G := W) ν C.chart
  let f := localLift S.bundle C T
  let A : V → Model 4 → AdjointModel := fun z v =>
    C.fiberIsometry z
      (a (coverPoint ν C.chart z) ![coverTangent ν C.chart z v])
  have hf : ContDiffOn ℝ ∞ f V :=
    cover_local_lift_smooth S.bundle S.adjoint C T hs
  have hread (z : V) :
      f z.val = C.fiberIsometry z (T (coverPoint ν C.chart z)) := by
    dsimp only [f, localLift]
    exact dite_eq_left z.property
  have hunit : ∀ z ∈ V, ‖f z‖ = 1 := by
    intro z hz
    let q : V := ⟨z, hz⟩
    calc
      ‖f z‖ = ‖C.fiberIsometry q (T (coverPoint ν C.chart q))‖ :=
        congrArg norm (hread q)
      _ = ‖T (coverPoint ν C.chart q)‖ := (C.fiberIsometry q).norm_map _
      _ = 1 := hu _
  have hA : ∀ᶠ z in 𝓝 x, ∀ hz : z ∈ V, ∀ v : Model 4,
      ‖A ⟨z, hz⟩ v‖ ≤ L * ‖v‖ := by
    filter_upwards [hnear] with z hz
    intro h v
    dsimp only [A]
    rw [(C.fiberIsometry ⟨z, h⟩).norm_map]
    exact hz h v
  obtain ⟨r, hr, hsub, hball⟩ := choose_ball U C.uniformizing_open B hB.1
    x hx (fun z => ∀ hz : z ∈ V, ∀ v : Model 4, ‖A ⟨z, hz⟩ v‖ ≤ L * ‖v‖) hA
  have hparallel (z : V) (v : Model 4) :
      fderiv ℝ f z.val v + B z.val v (f z.val) +
        originalModelCommutatorBilinear (A z v) (f z.val) = 0 := by
    let p := coverPoint ν C.chart z
    let w := coverTangent ν C.chart z v
    let b := a p ![w]
    let I := C.fiberIsometry z
    have hcov : fderiv ℝ f z.val v + B z.val v (f z.val) =
        I (S.nativeAdjoint.val T p w) := by
      have h := hB.2.2 T hs z v
      rw [fderivWithin_of_isOpen C.offAxis_open z.property] at h
      exact h
    have hbr : originalModelCommutatorBilinear (A z v) (f z.val) =
        I (originalAdjointCommutator (S.bundle.Fiber p) b (T p)) := by
      rw [hread z]
      exact (cover_bracket C z b (T p)).symm
    calc
      _ = I (S.nativeAdjoint.val T p w) +
          I (originalAdjointCommutator (S.bundle.Fiber p) b (T p)) :=
        congrArg₂ (· + ·) hcov hbr
      _ = I (S.nativeAdjoint.val T p w +
          originalAdjointCommutator (S.bundle.Fiber p) b (T p)) :=
        (map_add I _ _).symm
      _ = I 0 := congrArg (fun t => I t) (hpar p w)
      _ = 0 := map_zero I
  have heq : ∀ z ∈ Metric.ball x r, z ∈ V →
      ∀ v : Model 4, ∃ b : AdjointModel, ‖b‖ ≤ L * ‖v‖ ∧
        fderiv ℝ f z v + B z v (f z) + originalModelCommutatorBilinear b (f z) = 0 := by
    intro z hz hoff v
    exact ⟨A ⟨z, hoff⟩ v, (hball z hz).2 hoff v, hparallel ⟨z, hoff⟩ v⟩
  obtain ⟨F, hc, hagree, D, hD, hLip⟩ :=
    extend_lift ν C.chart C.offAxis_open x r hr hsub f hf hunit B L hL
      (fun z hz => (hball z hz).1) heq
  refine ⟨F, hc, ?_, r, D, hr, hD, hLip⟩
  filter_upwards [hagree] with z hz
  intro hoff
  exact (hz hoff).trans (hread ⟨z, hoff⟩)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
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
    ∀ (n : CovariantTensor S.bundle 0) (a : CovariantTensor S.bundle 1),
    let T : ASDAdjoint.Section S.bundle := fun p => n p 0
    ASDAdjoint.SmoothSection S.bundle S.adjoint T →
    (∀ p, ‖T p‖ = 1) →
    (∀ p v, S.nativeAdjoint.val T p v +
      originalAdjointCommutator (S.bundle.Fiber p) (a p ![v]) (T p) = 0) →
    ∀ s : Completion.Surface disk,
      let C := S.atlas.charts s
      ∀ x ∈ ASDGeometry.uniformizingSource W ν C.chart,
      (∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ z in 𝓝 x,
        ∀ hz : z ∈ OffAxisSource (G := W) ν C.chart, ∀ v : Model 4,
          ‖a (coverPoint ν C.chart ⟨z, hz⟩) ![coverTangent ν C.chart ⟨z, hz⟩ v]‖ ≤
            L * ‖v‖) →
      ∃ F : Model 4 → AdjointModel, ContinuousAt F x ∧
        (∀ᶠ z in 𝓝 x, ∀ hz : z ∈ OffAxisSource (G := W) ν C.chart,
          F z = C.fiberIsometry ⟨z, hz⟩ (n (coverPoint ν C.chart ⟨z, hz⟩) 0)) ∧
        ∃ r D : ℝ, 0 < r ∧ 0 ≤ D ∧
          ∀ z ∈ Metric.ball x r, ∀ y ∈ Metric.ball x r,
            ‖F z - F y‖ ≤ D * ‖z - y‖ := one_bounded_connection_difference_extends_the_actual_unit_lift_at_its_center.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOneBoundedConnectionDifferenceExtendsTheActualUnitLiftAtItsCenter
