import KnotHolonomy.Geometry.SurfaceLocalGeometry
import KnotHolonomy.Unknotting.SphereChart
import KnotHolonomy.Topology.ComplexLinearLocalWinding
import Mathlib.LinearAlgebra.Orientation
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic
import KnotHolonomy.ProofExecution20261021.Task0304BallSafeNormalTransitions
import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalPlanes
import KnotHolonomy.ProofExecution20261021.Task0304ActualProductBallMeridianIso
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import KnotHolonomy.ProofExecution20261021.Task0304ActualOverlapMeridianEvaluation
import KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.AddCircle.Defs
import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalCircleAction
import KnotHolonomy.Topology.ComplexLinearLocalWinding
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Homotopy.Path
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-!
SOURCE-ONLY M353 draft. Native/printer execution waits Root model gate and registration.
The final consumer retains M347's SAME original packet, witnesses, mu/F and fourteen
orientation/quarter-turn/action conclusions. Sign-scaled G/muG are additional outputs.
The actual meridian comparison uses a cross-basis real determinant of arbitrary c,
not an ill-typed determinant between distinct carriers, nor a positiveGL2 isometry.
Only fixed-centre affine normal slices are used. No global framing/tube/W supplied.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
open KnotHolonomy.Unknotting

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualNormalMeridianSign

open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304ActualGeometricPathAvoidance
open Task0304ActualLocalMeridianFunctional Task0304ActualProductBallMeridianIso
open Task0304ActualWholeOverlapRelativeAgreement Task0304ActualGlobalMeridianFunctional
open Task0304ActualGlobalMeridianMonodromy
open Task0304ActualConvexMeridianCocycle Task0304ActualCechPartitionCircle
open Task0304ActualCircleCharacterRealization Task0304ActualPacketCircleMeridianMap
open Task0304ActualSameCirclePatchLog Task0304ActualCutoffCircleHomotopy
open Task0304ActualPacketNormalPlanes Task0304ActualNormalTotalSpace
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding

private def meridianColumns (a b : SphereChart.E4) : Plane →L[ℝ] SphereChart.E4 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b

private def meridianPlaneBasis : Basis (Fin 2) ℝ Plane :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

private def meridianCoordinateBasis (N : Submodule ℝ SphereChart.E4)
    (n : Plane ≃L[ℝ] N) : Basis (Fin 2) ℝ N :=
  meridianPlaneBasis.map n.toLinearEquiv

private theorem meridianCoordinateBasis_columns (N : Submodule ℝ SphereChart.E4)
    (n : Plane ≃L[ℝ] N) (L : Plane →L[ℝ] SphereChart.E4)
    (hn : ∀ t : Plane, (n t : SphereChart.E4) = L t) :
    meridianColumns (meridianCoordinateBasis N n 0 : SphereChart.E4)
      (meridianCoordinateBasis N n 1 : SphereChart.E4) = L := by
  apply ContinuousLinearMap.ext
  intro z
  have hz : z = z 0 • meridianPlaneBasis 0 + z 1 • meridianPlaneBasis 1 := by
    simpa only [Fin.sum_univ_two, meridianPlaneBasis, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr z).symm
  change z 0 • (n (meridianPlaneBasis 0) : SphereChart.E4) +
      z 1 • (n (meridianPlaneBasis 1) : SphereChart.E4) = L z
  rw [hn, hn]
  calc
    z 0 • L (meridianPlaneBasis 0) + z 1 • L (meridianPlaneBasis 1) =
        L (z 0 • meridianPlaneBasis 0 + z 1 • meridianPlaneBasis 1) := by
      rw [map_add, map_smul, map_smul]
    _ = L z := congrArg L hz.symm

private theorem meridian_recenter_derivative
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (d : OpenPartialHomeomorph X Plane)
    (hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (hp : p ∈ d.source) :
    fderiv ℝ (surfaceParameterization i d p) 0 =
      fderiv ℝ (fun z : Plane => i (d.symm z)) (d p) := by
  have hinv : ContMDiffAt (𝓡 2) (𝓡 2) ∞ d.symm (d p) :=
    contMDiffAt_symm_of_mem_maximalAtlas hd (d.map_source hp)
  have houter : DifferentiableAt ℝ (fun z : Plane => i (d.symm z)) (d p) :=
    (hiSmooth.contMDiffAt.comp (d p) hinv).contDiffAt.differentiableAt (by simp)
  have houter0 : DifferentiableAt ℝ (fun z : Plane => i (d.symm z))
      ((0 : Plane) + d p) := by simpa only [zero_add] using houter
  have hinner : HasFDerivAt (fun z : Plane => z + d p)
      (ContinuousLinearMap.id ℝ Plane) (0 : Plane) :=
    (hasFDerivAt_id (0 : Plane)).add_const (d p)
  have hcomp := houter0.hasFDerivAt.comp (0 : Plane) hinner
  change fderiv ℝ (fun z : Plane => i (d.symm (z + d p))) 0 =
    fderiv ℝ (fun z : Plane => i (d.symm z)) (d p)
  simpa only [Function.comp_def, zero_add, ContinuousLinearMap.comp_id]
    using hcomp.fderiv

private theorem meridianCoordinateBasis_positive
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (Dp : LocalNormalChartData e i C p)
    (n : Plane ≃L[ℝ] normalPlane X i p)
    (hn : ∀ t : Plane, (n t : SphereChart.E4) = Dp.N t)
    (o : Orientation ℝ (normalPlane X i p) (Fin 2))
    (hOrient : ∀ (d : OpenPartialHomeomorph X Plane), d ∈ C → p ∈ d.source →
      ∀ b : Basis (Fin 2) ℝ (normalPlane X i p),
        b.orientation = o ↔ 0 < LinearMap.det
          (e.symm.toContinuousLinearMap.comp
            ((fderiv ℝ (fun z : Plane => i (d.symm z)) (d p)).comp
              (ContinuousLinearMap.fst ℝ Plane Plane) +
              (meridianColumns (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)).comp
                (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap) :
    (meridianCoordinateBasis (normalPlane X i p) n).orientation = o := by
  apply (hOrient Dp.d Dp.mem_cover Dp.mem_source _).mpr
  rw [meridianCoordinateBasis_columns _ n Dp.N hn]
  rw [← meridian_recenter_derivative X i hiSmooth Dp.d (hMax Dp.mem_cover)
    p Dp.mem_source]
  exact Dp.ambient_center_positive

private theorem meridian_quarterTurn_basis_zero
    (N : Submodule ℝ SphereChart.E4) (b : OrthonormalBasis (Fin 2) ℝ N)
    (J : SphereChart.E4 →L[ℝ] SphereChart.E4)
    (hJ : J = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
      InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) :
    J (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) := by
  have h00 : ⟪(b 0 : SphereChart.E4),(b 0 : SphereChart.E4)⟫_ℝ = 1 := b.inner_eq_one 0
  have h10 : ⟪(b 1 : SphereChart.E4),(b 0 : SphereChart.E4)⟫_ℝ = 0 :=
    b.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)
  rw [hJ, ContinuousLinearMap.sub_apply, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, h00, h10]
  simp

private theorem meridian_same_action_orbit
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X] (i : X → SphereChart.E4)
    (p : X) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p))
    (quarterTurn : X → SphereChart.E4 →L[ℝ] SphereChart.E4)
    (R : C(Circle × normalTotalSpace X i, normalTotalSpace X i))
    (Ru : C(Circle × unitNormalTotalSpace X i, unitNormalTotalSpace X i))
    (hJ : quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4))
    (hR : ∀ (z : Circle) (v : normalTotalSpace X i),
      (R (z,v)).val.2 = (z : ℂ).re • v.val.2 +
        (z : ℂ).im • quarterTurn v.val.1 v.val.2)
    (hRu : ∀ (z : Circle) (v : unitNormalTotalSpace X i),
      (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 +
        (z : ℂ).im • quarterTurn v.val.1 v.val.2)
    (ε : ℝ) (nu : Circle → SphereChart.E4)
    (hnu : ∀ z : Circle, nu z = i p + ε •
      ((z : ℂ).re • (b 0 : SphereChart.E4) + (z : ℂ).im • (b 1 : SphereChart.E4))) :
    ∃ v0 : unitNormalTotalSpace X i,
      v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
      ∀ z : Circle, nu z = i p + ε • (Ru (z,v0)).val.2 ∧
        nu z = i p + ε • (R (z,⟨v0.val,v0.property.1⟩)).val.2 := by
  let v0 : unitNormalTotalSpace X i :=
    ⟨(p,(b 0 : SphereChart.E4)), (b 0).property, b.norm_eq_one 0⟩
  refine ⟨v0,rfl,rfl,?_⟩
  intro z
  constructor
  · rw [hnu, hRu]
    change i p + ε • ((z : ℂ).re • (b 0 : SphereChart.E4) +
      (z : ℂ).im • (b 1 : SphereChart.E4)) =
        i p + ε • ((z : ℂ).re • (b 0 : SphereChart.E4) +
          (z : ℂ).im • quarterTurn p (b 0 : SphereChart.E4))
    rw [hJ]
  · rw [hnu, hR]
    change i p + ε • ((z : ℂ).re • (b 0 : SphereChart.E4) +
      (z : ℂ).im • (b 1 : SphereChart.E4)) =
        i p + ε • ((z : ℂ).re • (b 0 : SphereChart.E4) +
          (z : ℂ).im • quarterTurn p (b 0 : SphereChart.E4))
    rw [hJ]

private theorem meridian_push_signed_class
    (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a)
    (mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ K}) →ₗ[ℤ] ℤ)
    (sigma : ℤ) (nu : C(Circle, PuncturedPatch c E K a D))
    (hPositive : mu (((H1ZFunctor.{u}).map (TopCat.ofHom
      (globalPuncturedPatchInclusion.{u} c E K a D))).hom
        (loopClassZ (liftedPatchPositiveLoop.{u} c E K hZero a D))) = 1)
    (hClass : loopClassZ ((positiveLoop.map nu.continuous).map
      (continuous_uliftUp (X := PuncturedPatch c E K a D))) =
        sigma • loopClassZ (liftedPatchPositiveLoop.{u} c E K hZero a D)) :
    mu (loopClassZ (((positiveLoop.map nu.continuous).map
      (continuous_uliftUp (X := PuncturedPatch c E K a D))).map
        (globalPuncturedPatchInclusion.{u} c E K a D).continuous)) = sigma := by
  let localGamma := (positiveLoop.map nu.continuous).map
    (continuous_uliftUp (X := PuncturedPatch c E K a D))
  let inc := globalPuncturedPatchInclusion.{u} c E K a D
  have hMap : ((H1ZFunctor.{u}).map (TopCat.ofHom inc)).hom
      (loopClassZ localGamma) = loopClassZ (localGamma.map inc.continuous) := by
    rw [loopClassZ_map]
  calc
    mu (loopClassZ (localGamma.map inc.continuous)) =
        mu (((H1ZFunctor.{u}).map (TopCat.ofHom inc)).hom (loopClassZ localGamma)) :=
      congrArg mu hMap.symm
    _ = mu (((H1ZFunctor.{u}).map (TopCat.ofHom inc)).hom
        (sigma • loopClassZ (liftedPatchPositiveLoop.{u} c E K hZero a D))) :=
      congrArg (fun z => mu (((H1ZFunctor.{u}).map (TopCat.ofHom inc)).hom z)) hClass
    _ = sigma := by
      rw [map_zsmul, map_zsmul, hPositive]
      simp [smul_eq_mul]

-- BEGIN integrated private fragment: normal_geometry
private theorem normalChart_affine_at_centre
    {X : Type u} [TopologicalSpace X]
    (i : X → SphereChart.E4)
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane)) (p : X)
    (Dp : LocalNormalChartData e i C p) (t : Plane) :
    Dp.E.symm (0,t) = i p + Dp.N t := by
  rw [Dp.inverse_formula]
  simp only [ambientParameterization, surfaceParameterization, zero_add,
    Dp.d.left_inv Dp.mem_source]

private theorem normalChart_tangent_range
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ x : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i x))
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (Dp : LocalNormalChartData e i C p) :
    (fderiv ℝ (surfaceParameterization i Dp.d p) 0).range = tangentPlane X i p := by
  have hp : Dp.d p ∈ Dp.d.target := Dp.d.map_source Dp.mem_source
  have hFixed := ((fixedChart_derivative_family X i hiSmooth hiImm Dp.d
    (hMax Dp.mem_cover)).2 (Dp.d p) hp).2
  have hShift : fderiv ℝ (surfaceParameterization i Dp.d p) 0 =
      fderiv ℝ (fun z : Plane => i (Dp.d.symm z)) (Dp.d p) := by
    exact meridian_recenter_derivative X i hiSmooth Dp.d (hMax Dp.mem_cover)
      p Dp.mem_source
  rw [hShift]
  simpa only [Dp.d.left_inv Dp.mem_source] using hFixed

private theorem normalChart_N_range
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ x : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i x))
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (Dp : LocalNormalChartData e i C p) :
    Dp.N.range = normalPlane X i p := by
  have hL := normalChart_tangent_range X i hiSmooth hiImm e C hMax p Dp
  have hle : Dp.N.range ≤ normalPlane X i p := by
    rintro v ⟨t,rfl⟩
    change Dp.N t ∈ (tangentPlane X i p)ᗮ
    apply ((tangentPlane X i p).mem_orthogonal (Dp.N t)).2
    intro w hw
    rw [← hL] at hw
    obtain ⟨a,rfl⟩ := hw
    exact Dp.orthogonal a t
  apply Submodule.eq_of_le_of_finrank_eq hle
  calc
    Module.finrank ℝ Dp.N.range = Module.finrank ℝ Plane :=
      LinearMap.finrank_range_of_inj (f := Dp.N.toLinearMap) Dp.normal_injective
    _ = 2 := by simp only [Plane, finrank_euclideanSpace_fin]
    _ = Module.finrank ℝ (normalPlane X i p) :=
      (normalPlane_finrank X i p (hiImm p)).symm

private def normalChartEquiv
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ x : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i x))
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (Dp : LocalNormalChartData e i C p) :
    Plane ≃L[ℝ] normalPlane X i p := by
  have hRange := normalChart_N_range X i hiSmooth hiImm e C hMax p Dp
  let f : Plane →ₗ[ℝ] normalPlane X i p :=
    LinearMap.codRestrict (normalPlane X i p) Dp.N.toLinearMap (fun t => by
      rw [← hRange]
      exact ⟨t,rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro s t hst
      apply Dp.normal_injective
      exact congrArg (fun v : normalPlane X i p => (v : SphereChart.E4)) hst
    · intro v
      have hv : (v : SphereChart.E4) ∈ Dp.N.range := by
        rw [hRange]
        exact v.property
      obtain ⟨t,ht⟩ := hv
      refine ⟨t,?_⟩
      exact Subtype.ext ht
  exact (LinearEquiv.ofBijective f hf).toContinuousLinearEquiv

private theorem normalChartEquiv_coe
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ x : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i x))
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (Dp : LocalNormalChartData e i C p) (t : Plane) :
    (normalChartEquiv X i hiSmooth hiImm e C hMax p Dp t : SphereChart.E4) = Dp.N t := by
  rfl

/-- The exact real-linear complex map requested by the sign consumer.
It is defined for EVERY orthonormal basis; positivity is not assumed here. -/
private def metricNormalComplexLinearMap
    {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (p : X)
    (n : Plane ≃L[ℝ] normalPlane X i p) (c : Plane ≃L[ℝ] ℂ)
    (b : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p)) : ℂ →L[ℝ] ℂ :=
  c.toContinuousLinearMap.comp
    (n.symm.toContinuousLinearMap.comp
      (Complex.isometryOfOrthonormal b).toLinearIsometry.toContinuousLinearMap)

private theorem metricNormalComplexLinearMap_apply
    {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (p : X)
    (n : Plane ≃L[ℝ] normalPlane X i p) (c : Plane ≃L[ℝ] ℂ)
    (b : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p)) (z : ℂ) :
    metricNormalComplexLinearMap i p n c b z =
      c (n.symm (z.re • b 0 + z.im • b 1)) := by
  change c (n.symm (Complex.isometryOfOrthonormal b z)) = _
  rw [Complex.isometryOfOrthonormal_apply]

/-- Given the actual n induced by Dp.N, one radius works for ALL ON bases. -/
private theorem metricNormalCircles_of_actual_equiv
    {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4)
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane)) (p : X)
    (Dp : LocalNormalChartData e i C p)
    (n : Plane ≃L[ℝ] normalPlane X i p)
    (hnCoe : ∀ t : Plane, (n t : SphereChart.E4) = Dp.N t)
    (c : Plane ≃L[ℝ] ℂ) (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ Dp.E.source, y ∈ K ↔ (Dp.E y).2 = 0)
    (D : ProductBallData c Dp.E 0) :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ (ε : ℝ), 0 < ε → ε < ε0 →
      ∀ b : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p),
      ∃ nu : C(Circle, PuncturedPatch c Dp.E K 0 D),
        (∀ z : Circle, (nu z).val = i p + ε •
          ((z : ℂ).re • (b 0 : SphereChart.E4) +
            (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
        (∀ z : Circle, c ((Dp.E (nu z)).2) =
          (ε : ℂ) * metricNormalComplexLinearMap i p n c b (z : ℂ)) := by
  classical
  let k : normalPlane X i p →L[ℝ] ℂ :=
    c.toContinuousLinearMap.comp n.symm.toContinuousLinearMap
  let ε0 : ℝ := D.η / (1 + ‖k‖)
  have hden : 0 < 1 + ‖k‖ := by positivity
  refine ⟨ε0, div_pos D.normal_positive hden, ?_⟩
  intro ε hε hεsmall b
  have hbound : ε * (1 + ‖k‖) < D.η :=
    (lt_div_iff₀ hden).mp hεsmall
  let w : C(Circle, normalPlane X i p) :=
    ⟨fun z => Complex.isometryOfOrthonormal b (z : ℂ),
      (Complex.isometryOfOrthonormal b).continuous.comp continuous_subtype_val⟩
  have hwNorm (z : Circle) : ‖w z‖ = 1 := by
    calc
      ‖w z‖ = ‖(z : ℂ)‖ := (Complex.isometryOfOrthonormal b).norm_map _
      _ = 1 := Circle.norm_coe z
  let t : Circle → Plane := fun z => n.symm (ε • w z)
  have hcNorm (z : Circle) : ‖c (t z)‖ < D.η := by
    calc
      ‖c (t z)‖ = ‖k (ε • w z)‖ := rfl
      _ ≤ ‖k‖ * ‖ε • w z‖ := k.le_opNorm _
      _ = ‖k‖ * ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε, hwNorm z, mul_one]
      _ < (1 + ‖k‖) * ε := by nlinarith
      _ < D.η := by nlinarith [hbound]
  have ht (z : Circle) : (0,t z) ∈ Dp.E.target := by
    have hz : c (t z) ∈ Metric.ball (0 : ℂ) D.η := by
      simpa only [Metric.mem_ball, dist_zero_right] using hcNorm z
    simpa only [c.symm_apply_apply] using
      D.target (0 : Plane) (Metric.mem_ball_self D.tangent_positive) (c (t z)) hz
  have hwAmbient : Continuous (fun z : Circle => (w z : SphereChart.E4)) :=
    continuous_subtype_val.comp w.continuous
  let y : C(Circle, SphereChart.E4) :=
    ⟨fun z => i p + ε • (w z : SphereChart.E4),
      (continuous_const : Continuous (fun _ : Circle => i p)).add
        ((continuous_const : Continuous (fun _ : Circle => (ε : ℝ))).smul hwAmbient)⟩
  have hyInverse (z : Circle) : y z = Dp.E.symm (0,t z) := by
    rw [normalChart_affine_at_centre i e C p Dp]
    change i p + ε • (w z : SphereChart.E4) = i p + Dp.N (t z)
    congr 1
    rw [← hnCoe (t z)]
    exact congrArg (fun v : normalPlane X i p => (v : SphereChart.E4))
      (n.apply_symm_apply (ε • w z)).symm
  have hySource (z : Circle) : y z ∈ Dp.E.source := by
    rw [hyInverse z]
    exact Dp.E.map_target (ht z)
  have hyCoordinate (z : Circle) : Dp.E (y z) = (0,t z) := by
    rw [hyInverse z]
    exact Dp.E.right_inv (ht z)
  have htNe (z : Circle) : t z ≠ 0 := by
    intro hz
    change n.symm (ε • w z) = 0 at hz
    have H := congrArg n hz
    rw [n.apply_symm_apply, map_zero] at H
    have hwNe : w z ≠ 0 := by
      intro hw
      have Hn := hwNorm z
      rw [hw, norm_zero] at Hn
      exact zero_ne_one Hn
    exact (smul_ne_zero hε.ne' hwNe) H
  have hyAvoid (z : Circle) : y z ∉ K := by
    intro hyK
    have hz := (hZero (y z) (hySource z)).mp hyK
    rw [hyCoordinate z] at hz
    exact htNe z hz
  have hyMem (z : Circle) : y z ∈ puncturedPatchSet c Dp.E K 0 D := by
    change (y z ∈ Dp.E.source ∧ (Dp.E (y z)).1 ∈ Metric.ball 0 D.ρ ∧
      c ((Dp.E (y z)).2) ∈ Metric.ball (0 : ℂ) D.η) ∧ y z ∉ K
    refine ⟨⟨hySource z, ?_, ?_⟩, hyAvoid z⟩
    · rw [hyCoordinate z]
      exact Metric.mem_ball_self D.tangent_positive
    · rw [hyCoordinate z]
      simpa only [Metric.mem_ball, dist_zero_right] using hcNorm z
  let nu : C(Circle, PuncturedPatch c Dp.E K 0 D) :=
    ⟨fun z => ⟨y z,hyMem z⟩, y.continuous.subtype_mk _⟩
  refine ⟨nu, ?_, ?_⟩
  · intro z
    change i p + ε • (w z : SphereChart.E4) = _
    exact congrArg (fun v : normalPlane X i p => i p + ε • (v : SphereChart.E4))
      (Complex.isometryOfOrthonormal_apply b (z : ℂ))
  · intro z
    change c ((Dp.E (y z)).2) = _
    rw [hyCoordinate z]
    change c (n.symm (ε • w z)) =
      (ε : ℂ) * c (n.symm (w z))
    rw [map_smul, map_smul, Complex.real_smul]

/-- Integration header: no geometric equivalence is an unproved input here. -/
private theorem actualNormalEquiv_and_uniformMetricCircles
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X]
    (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ x : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i x))
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (p : X) (Dp : LocalNormalChartData e i C p)
    (c : Plane ≃L[ℝ] ℂ) (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ Dp.E.source, y ∈ K ↔ (Dp.E y).2 = 0)
    (D : ProductBallData c Dp.E 0) :
    ∃ n : Plane ≃L[ℝ] normalPlane X i p,
      (∀ t : Plane, (n t : SphereChart.E4) = Dp.N t) ∧
      ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ (ε : ℝ), 0 < ε → ε < ε0 →
        ∀ b : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p),
        ∃ nu : C(Circle, PuncturedPatch c Dp.E K 0 D),
          (∀ z : Circle, (nu z).val = i p + ε •
            ((z : ℂ).re • (b 0 : SphereChart.E4) +
              (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
          (∀ z : Circle, c ((Dp.E (nu z)).2) =
            (ε : ℂ) * metricNormalComplexLinearMap i p n c b (z : ℂ)) := by
  let n := normalChartEquiv X i hiSmooth hiImm e C hMax p Dp
  have hnCoe : ∀ t : Plane, (n t : SphereChart.E4) = Dp.N t :=
    normalChartEquiv_coe X i hiSmooth hiImm e C hMax p Dp
  refine ⟨n,hnCoe,?_⟩
  exact metricNormalCircles_of_actual_equiv i e C p Dp n hnCoe c K hZero D
-- END integrated private fragment: normal_geometry


-- BEGIN integrated private fragment: winding_h1
open KnotHolonomy.Geometry SurfaceLocalGeometry
open KnotHolonomy.Unknotting
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open Task0304BallSafeDependentPacket Task0304BallSafeNormalTransitions
open Task0304BallSafePositiveNormalCircle Task0304ActualLocalMeridianFunctional
open Task0304ActualProductBallMeridianIso
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Topology.CircleFundamentalGroup

-- These are the fixed accepted M171 helper names. In particular the raw/based
-- equality is proved there from phaseRotationHomotopy and Hn homotopy invariance.
open private circleBase circleDown circleMapLoop rawDirectionMap
  raw_based_circleLoopClassZ loopClassZ_cast circleFunctional_loop
  from KnotHolonomy.ProofExecution20261021.Task0304ActualOverlapMeridianEvaluation

/-- Unconditional based-loop evaluation, retaining the actual initial-phase
cast. This is a computation of the existing functional, not a period input. -/
private theorem m353_circleFunctional_based_value (F : C(Circle, NonzeroComplex)) :
    liftedCircleFunctional
      (loopClassZ (circleMapLoop.{u} (basedDirectionMap F))) =
      Multiplicative.toAdd (circlePi1EquivInt
        (FundamentalGroup.mapOfEq (basedDirectionMap F)
          (basedDirectionMap_one F) positiveClass)) := by
  let B : C(Circle, Circle) := basedDirectionMap F
  have hb : B 1 = (1 : Circle) := basedDirectionMap_one F
  let delta : Path (1 : Circle) 1 :=
    (positiveLoop.map B.continuous).cast hb.symm hb.symm
  have hDelta : FundamentalGroup.fromPath ⟦delta⟧ =
      FundamentalGroup.mapOfEq B hb positiveClass := by
    rw [FundamentalGroup.mapOfEq_apply]
    change (⟦delta⟧ : Path.Homotopic.Quotient (1 : Circle) 1) =
      ((Path.Homotopic.Quotient.mk positiveLoop).map B).cast hb.symm hb.symm
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    rfl
  have hDown : FundamentalGroup.mapOfEq
      (circleDown : C(ULift.{u} Circle, Circle)) rfl
      (FundamentalGroup.fromPath ⟦delta.map continuous_uliftUp⟧) =
      FundamentalGroup.fromPath ⟦delta⟧ := by
    simp only [FundamentalGroup.mapOfEq_apply,
      Path.Homotopic.Quotient.cast_rfl_rfl]
    change (⟦(delta.map continuous_uliftUp).map continuous_uliftDown⟧ :
      Path.Homotopic.Quotient (1 : Circle) 1) = ⟦delta⟧
    congr 1
  have hValue : liftedCircleFunctional
      (loopClassZ (delta.map continuous_uliftUp :
        Path (circleBase : ULift.{u} Circle) circleBase)) =
      Multiplicative.toAdd (circlePi1EquivInt
        (FundamentalGroup.mapOfEq B hb positiveClass)) := by
    refine (circleFunctional_loop (delta.map continuous_uliftUp :
      Path (circleBase : ULift.{u} Circle) circleBase)).trans ?_
    exact (congrArg (fun q => Multiplicative.toAdd (circlePi1EquivInt q)) hDown).trans
      (congrArg (fun q => Multiplicative.toAdd (circlePi1EquivInt q)) hDelta)
  have hbLift : (ULift.up (B 1) : ULift.{u} Circle) = circleBase :=
    congrArg ULift.up hb
  have hPath : (circleMapLoop.{u} B).cast hbLift.symm hbLift.symm =
      delta.map continuous_uliftUp := by
    apply Path.ext
    rfl
  have hClass := loopClassZ_cast hbLift (circleMapLoop.{u} B)
  rw [← hClass, hPath]
  exact hValue

/-- Actual determinant sign of an invertible real linear circle map, before
passing to the punctured patch. The raw loop may start at any Circle phase. -/
private theorem m353_circleFunctional_raw_linear
    (L : ℂ →L[ℝ] ℂ) (hL : (realMatrix L).det ≠ 0)
    (epsilon : ℝ) (hEpsilon : 0 < epsilon) :
    liftedCircleFunctional
      (loopClassZ (circleMapLoop.{u}
        (rawDirectionMap (linearCircleMap L hL epsilon hEpsilon)))) =
      (if 0 < (realMatrix L).det then (1 : ℤ) else -1) := by
  rw [raw_based_circleLoopClassZ, m353_circleFunctional_based_value]
  rcases lt_or_gt_of_ne hL with hneg | hpos
  · rw [negative_linear_winding L hneg epsilon hEpsilon,
      negative_generator_normalization]
    rw [if_neg (not_lt.mpr hneg.le)]
    rfl
  · rw [positive_linear_winding L hpos epsilon hEpsilon,
      positive_generator_normalization]
    rw [if_pos hpos]
    rfl

/-- Naturality on the literal lifted physical loop. The only cast is an equality
of actual target points; the phase comparison remains on H1, not based pi1. -/
private theorem m353_restricted_circle_value
    (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a)
    (nu : C(Circle, PuncturedPatch c E K a D))
    (F : C(Circle, NonzeroComplex))
    (hCoordinate : ∀ z : Circle,
      localNormalCoordinate c E K hZero (puncturedPatchInclusion c E K a D (nu z)) = F z) :
    restrictedMeridianFunctional c E K hZero a D
      (loopClassZ (((positiveLoop.map nu.continuous).map
        (continuous_uliftUp (X := PuncturedPatch c E K a D))) :
          Path (ULift.up (nu 1) : ULift.{u} (PuncturedPatch c E K a D))
            (ULift.up (nu 1)))) =
      liftedCircleFunctional (loopClassZ (circleMapLoop.{u} (rawDirectionMap F))) := by
  let gamma : Path (ULift.up (nu 1) : ULift.{u} (PuncturedPatch c E K a D))
      (ULift.up (nu 1)) :=
    (positiveLoop.map nu.continuous).map continuous_uliftUp
  let inc := liftedPuncturedPatchInclusion.{u} c E K a D
  let dir := liftedLocalDirection.{u} c E K hZero
  have hb : dir (inc (ULift.up (nu 1))) =
      (ULift.up (rawDirectionMap F 1) : ULift.{u} Circle) := by
    apply ULift.ext
    exact congrArg unitDirection (hCoordinate 1)
  have hPath : ((gamma.map inc.continuous).map dir.continuous).cast hb.symm hb.symm =
      circleMapLoop.{u} (rawDirectionMap F) := by
    apply Path.ext
    funext t
    apply ULift.ext
    exact congrArg unitDirection (hCoordinate (positiveLoop t))
  change restrictedMeridianFunctional c E K hZero a D (loopClassZ gamma) = _
  calc
    restrictedMeridianFunctional c E K hZero a D (loopClassZ gamma) =
        localMeridianFunctional c E K hZero (loopClassZ (gamma.map inc.continuous)) := by
      change localMeridianFunctional c E K hZero
        (((H1ZFunctor.{u}).map (TopCat.ofHom inc)).hom (loopClassZ gamma)) = _
      rw [loopClassZ_map]
    _ = liftedCircleFunctional
        (loopClassZ ((gamma.map inc.continuous).map dir.continuous)) :=
      localMeridianFunctional_loop_naturality c E K hZero (gamma.map inc.continuous)
    _ = liftedCircleFunctional
        (loopClassZ (circleMapLoop.{u} (rawDirectionMap F))) := by
      have hClass := loopClassZ_cast hb ((gamma.map inc.continuous).map dir.continuous)
      rw [← hClass, hPath]

/-- Generic actual-patch winding sign. There is no period/functional-value
provider among the hypotheses. c is a CLE, not assumed to be an isometry. -/
private theorem m353_actual_patch_linear_circle_class
    (c : Plane ≃L[ℝ] ℂ)
    (E : OpenPartialHomeomorph SphereChart.E4 (Plane × Plane))
    (K : Set SphereChart.E4)
    (hZero : ∀ y ∈ E.source, y ∈ K ↔ (E y).2 = 0)
    (a : Plane) (D : ProductBallData c E a)
    (nu : C(Circle, PuncturedPatch c E K a D))
    (L : ℂ →L[ℝ] ℂ) (hL : (realMatrix L).det ≠ 0)
    (epsilon : ℝ) (hEpsilon : 0 < epsilon)
    (hCoordinate : ∀ z : Circle,
      c ((E (nu z).val).2) = epsilon • L (z : ℂ)) :
    loopClassZ (((positiveLoop.map nu.continuous).map
      (continuous_uliftUp (X := PuncturedPatch c E K a D))) :
        Path (ULift.up (nu 1) : ULift.{u} (PuncturedPatch c E K a D))
          (ULift.up (nu 1))) =
      (if 0 < (realMatrix L).det then (1 : ℤ) else -1) •
        loopClassZ (liftedPatchPositiveLoop.{u} c E K hZero a D) := by
  let F : C(Circle, NonzeroComplex) := linearCircleMap L hL epsilon hEpsilon
  have hF : ∀ z : Circle,
      localNormalCoordinate c E K hZero (puncturedPatchInclusion c E K a D (nu z)) = F z := by
    intro z
    apply Subtype.ext
    change c ((E (nu z).val).2) = L (epsilon • (z : ℂ))
    rw [hCoordinate z, map_smul]
  have hValue : restrictedMeridianFunctional c E K hZero a D
      (loopClassZ (((positiveLoop.map nu.continuous).map
        (continuous_uliftUp (X := PuncturedPatch c E K a D))) :
          Path (ULift.up (nu 1) : ULift.{u} (PuncturedPatch c E K a D))
            (ULift.up (nu 1)))) =
      (if 0 < (realMatrix L).det then (1 : ℤ) else -1) :=
    (m353_restricted_circle_value.{u} c E K hZero a D nu F hF).trans
      (m353_circleFunctional_raw_linear.{u} L hL epsilon hEpsilon)
  apply (restrictedMeridianLinearEquiv.{u} c E K hZero a D).injective
  change restrictedMeridianFunctional c E K hZero a D _ =
    restrictedMeridianFunctional c E K hZero a D _
  rw [map_zsmul, restrictedMeridianFunctional_positive]
  simpa only [smul_eq_mul, mul_one] using hValue
-- END integrated private fragment: winding_h1


-- BEGIN integrated private fragment: sign_scaled_periods
private def signScaledMu {X : Type u} [TopologicalSpace X]
    (sigma : ℤ) (mu : H1Z X →ₗ[ℤ] ℤ) : H1Z X →ₗ[ℤ] ℤ := sigma • mu

private def signScaledCircleMap {X : Type u} [TopologicalSpace X]
    (sigma : ℤ) (F : C(X, AddCircle (1 : ℝ))) : C(X, AddCircle (1 : ℝ)) := sigma • F

private theorem signScaledMu_apply {X : Type u} [TopologicalSpace X]
    (sigma : ℤ) (mu : H1Z X →ₗ[ℤ] ℤ) (z : H1Z X) :
    signScaledMu sigma mu z = sigma * mu z := by
  simp [signScaledMu, smul_eq_mul, zsmul_eq_mul]

private theorem signScaledCircleMap_apply {X : Type u} [TopologicalSpace X]
    (sigma : ℤ) (F : C(X, AddCircle (1 : ℝ))) (x : X) :
    signScaledCircleMap sigma F x = sigma • F x := by
  simp [signScaledCircleMap]

private theorem signScaledMu_ker {X : Type u} [TopologicalSpace X]
    (sigma : ℤ) (hSign : sigma = 1 ∨ sigma = -1)
    (mu : H1Z X →ₗ[ℤ] ℤ) :
    LinearMap.ker (signScaledMu sigma mu) = LinearMap.ker mu := by
  ext z
  change signScaledMu sigma mu z = 0 ↔ mu z = 0
  rw [signScaledMu_apply]
  rcases hSign with hSign | hSign
  · subst sigma
    simp
  · subst sigma
    simp

private theorem signScaled_actual_lift_periods {X : Type u} [TopologicalSpace X]
    (sigma : ℤ) (hSign : sigma = 1 ∨ sigma = -1)
    (mu : H1Z X →ₗ[ℤ] ℤ) (F : C(X, AddCircle (1 : ℝ)))
    (hAll : ∀ (x : X) (gamma : Path x x) (Gamma : C(I, ℝ)),
      (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
        Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) :
    ∀ (x : X) (gamma : Path x x) (GammaG : C(I, ℝ)),
      (∀ s, (GammaG s : AddCircle (1 : ℝ)) = signScaledCircleMap sigma F (gamma s)) →
        GammaG 1 - GammaG 0 = (signScaledMu sigma mu (loopClassZ gamma) : ℝ) := by
  intro x gamma GammaG hGammaG
  let GammaF : C(I, ℝ) := sigma • GammaG
  have hGammaF (s : I) : (GammaF s : AddCircle (1 : ℝ)) = F (gamma s) := by
    rcases hSign with hSign | hSign
    · subst sigma
      simpa [GammaF, signScaledCircleMap] using hGammaG s
    · subst sigma
      simpa [GammaF, signScaledCircleMap, AddCircle.coe_neg] using
        congrArg (fun z : AddCircle (1 : ℝ) => -z) (hGammaG s)
  have H := hAll x gamma GammaF hGammaF
  rcases hSign with hSign | hSign
  · subst sigma
    simpa [GammaF, signScaledMu] using H
  · subst sigma
    have H' : -GammaG 1 - -GammaG 0 = (mu (loopClassZ gamma) : ℝ) := by
      simpa [GammaF] using H
    have H'' : GammaG 1 - GammaG 0 = -(mu (loopClassZ gamma) : ℝ) := by
      linarith
    simpa [signScaledMu] using H''

private theorem signScaled_intrinsic_normalization {X : Type u} [TopologicalSpace X]
    (sigma : ℤ) (hSign : sigma = 1 ∨ sigma = -1)
    (mu : H1Z X →ₗ[ℤ] ℤ) (z : H1Z X) (hIntrinsic : mu z = sigma) :
    signScaledMu sigma mu z = 1 := by
  rw [signScaledMu_apply, hIntrinsic]
  rcases hSign with hs | hs
  · rw [hs]
    norm_num
  · rw [hs]
    norm_num

private theorem signScaled_intrinsic_lift_periods {X : Type u} [TopologicalSpace X]
    (sigma : ℤ) (hSign : sigma = 1 ∨ sigma = -1)
    (mu : H1Z X →ₗ[ℤ] ℤ) (F : C(X, AddCircle (1 : ℝ)))
    (hAll : ∀ (x : X) (gamma : Path x x) (Gamma : C(I, ℝ)),
      (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
        Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ))
    (x : X) (gamma : Path x x) (hIntrinsic : mu (loopClassZ gamma) = sigma) :
    signScaledMu sigma mu (loopClassZ gamma) = 1 ∧
      (∀ GammaF : C(I, ℝ),
        (∀ s, (GammaF s : AddCircle (1 : ℝ)) = F (gamma s)) →
          GammaF 1 - GammaF 0 = (sigma : ℝ)) ∧
      (∀ GammaG : C(I, ℝ),
        (∀ s, (GammaG s : AddCircle (1 : ℝ)) = signScaledCircleMap sigma F (gamma s)) →
          GammaG 1 - GammaG 0 = 1) := by
  have hScaled := signScaled_intrinsic_normalization sigma hSign mu
    (loopClassZ gamma) hIntrinsic
  refine ⟨hScaled, ?_, ?_⟩
  · intro GammaF hGammaF
    have H := hAll x gamma GammaF hGammaF
    simpa only [hIntrinsic] using H
  · intro GammaG hGammaG
    have H := signScaled_actual_lift_periods sigma hSign mu F hAll x gamma GammaG hGammaG
    rw [hScaled] at H
    simpa using H

private theorem exists_signScaled_circle_periods {X : Type u} [TopologicalSpace X]
    (sigma : ℤ) (hSign : sigma = 1 ∨ sigma = -1)
    (mu : H1Z X →ₗ[ℤ] ℤ) (F : C(X, AddCircle (1 : ℝ)))
    (hAll : ∀ (x : X) (gamma : Path x x) (Gamma : C(I, ℝ)),
      (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
        Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) :
    ∃ (muG : H1Z X →ₗ[ℤ] ℤ) (G : C(X, AddCircle (1 : ℝ))),
      (∀ z : H1Z X, muG z = sigma * mu z) ∧
      (∀ x : X, G x = sigma • F x) ∧
      LinearMap.ker muG = LinearMap.ker mu ∧
      (∀ (x : X) (gamma : Path x x) (GammaG : C(I, ℝ)),
        (∀ s, (GammaG s : AddCircle (1 : ℝ)) = G (gamma s)) →
          GammaG 1 - GammaG 0 = (muG (loopClassZ gamma) : ℝ)) ∧
      ∀ (x : X) (gamma : Path x x), mu (loopClassZ gamma) = sigma →
        muG (loopClassZ gamma) = 1 ∧
          (∀ GammaF : C(I, ℝ),
            (∀ s, (GammaF s : AddCircle (1 : ℝ)) = F (gamma s)) →
              GammaF 1 - GammaF 0 = (sigma : ℝ)) ∧
          (∀ GammaG : C(I, ℝ),
            (∀ s, (GammaG s : AddCircle (1 : ℝ)) = G (gamma s)) →
              GammaG 1 - GammaG 0 = 1) := by
  refine ⟨signScaledMu sigma mu, signScaledCircleMap sigma F,
    signScaledMu_apply sigma mu, signScaledCircleMap_apply sigma F,
    signScaledMu_ker sigma hSign mu,
    signScaled_actual_lift_periods sigma hSign mu F hAll, ?_⟩
  intro x gamma hIntrinsic
  exact signScaled_intrinsic_lift_periods sigma hSign mu F hAll x gamma hIntrinsic
-- END integrated private fragment: sign_scaled_periods

-- BEGIN integrated cross-basis sign fragment
open KnotHolonomy.Unknotting.SphereChart

private def stdPlaneBasis : Module.Basis (Fin 2) ℝ Plane :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

private def cMatrix (c : Plane ≃L[ℝ] ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix stdPlaneBasis Complex.basisOneI c.toLinearEquiv.toLinearMap

private def cDet (c : Plane ≃L[ℝ] ℂ) : ℝ := (cMatrix c).det

private def cSign (c : Plane ≃L[ℝ] ℂ) : ℤ := if 0 < cDet c then 1 else -1

private theorem cDet_ne_zero (c : Plane ≃L[ℝ] ℂ) : cDet c ≠ 0 := by
  change (LinearMap.toMatrix stdPlaneBasis Complex.basisOneI
    c.toLinearEquiv.toLinearMap).det ≠ 0
  exact (c.toLinearEquiv.isUnit_det stdPlaneBasis Complex.basisOneI).ne_zero

private theorem cSign_cases (c : Plane ≃L[ℝ] ℂ) : cSign c = 1 ∨ cSign c = -1 := by
  classical
  unfold cSign
  split_ifs <;> simp

private theorem cSign_sq (c : Plane ≃L[ℝ] ℂ) : cSign c ^ 2 = 1 := by
  rcases cSign_cases c with h | h <;> rw [h] <;> norm_num

private theorem cDet_pos_of_sign_one (c : Plane ≃L[ℝ] ℂ) (hs : cSign c = 1) :
    0 < cDet c := by
  by_contra h
  have hsign : cSign c = -1 := by simp only [cSign, if_neg h]
  rw [hsign] at hs
  norm_num at hs

private theorem cDet_neg_of_sign_neg_one (c : Plane ≃L[ℝ] ℂ) (hs : cSign c = -1) :
    cDet c < 0 := by
  have hnpos : ¬ 0 < cDet c := by
    intro hp
    have hsign : cSign c = 1 := by simp only [cSign, if_pos hp]
    rw [hsign] at hs
    norm_num at hs
  have hle : cDet c ≤ 0 := le_of_not_gt hnpos
  by_contra hnneg
  have hge : 0 ≤ cDet c := le_of_not_gt hnneg
  exact cDet_ne_zero c (le_antisymm hle hge)

/-- Concrete standard coordinate equivalence, e0 to 1 and e1 to I. -/
private def c0 : Plane ≃L[ℝ] ℂ :=
  (stdPlaneBasis.equiv Complex.basisOneI (Equiv.refl (Fin 2))).toContinuousLinearEquiv

private theorem c0_apply_basis (j : Fin 2) :
    c0 (stdPlaneBasis j) = Complex.basisOneI j := by
  change (stdPlaneBasis.equiv Complex.basisOneI (Equiv.refl (Fin 2)))
    (stdPlaneBasis j) = Complex.basisOneI j
  simp

private theorem c0_normalVector : c0 normalVector = 1 := by
  have h0 : normalVector = stdPlaneBasis 0 := by
    simp [stdPlaneBasis, normalVector, EuclideanSpace.basisFun_apply]
  rw [h0, c0_apply_basis]
  simp [Complex.coe_basisOneI]

private theorem c0_tangentVector : c0 tangentVector = Complex.I := by
  have h1 : tangentVector = stdPlaneBasis 1 := by
    simp [stdPlaneBasis, tangentVector, EuclideanSpace.basisFun_apply]
  rw [h1, c0_apply_basis]
  simp [Complex.coe_basisOneI]

private theorem c0_matrix : cMatrix c0 = 1 := by
  change LinearMap.toMatrix stdPlaneBasis Complex.basisOneI
    (stdPlaneBasis.equiv Complex.basisOneI (Equiv.refl (Fin 2))).toLinearMap = 1
  exact LinearMap.toMatrix_basis_equiv Complex.basisOneI stdPlaneBasis

private theorem c0_symm_matrix :
    LinearMap.toMatrix Complex.basisOneI stdPlaneBasis c0.symm.toLinearEquiv.toLinearMap = 1 := by
  change LinearMap.toMatrix Complex.basisOneI stdPlaneBasis
    (stdPlaneBasis.equiv Complex.basisOneI (Equiv.refl (Fin 2))).symm.toLinearMap = 1
  rw [Module.Basis.equiv_symm]
  change LinearMap.toMatrix Complex.basisOneI stdPlaneBasis
    (Complex.basisOneI.equiv stdPlaneBasis (Equiv.refl (Fin 2))).toLinearMap = 1
  exact LinearMap.toMatrix_basis_equiv stdPlaneBasis Complex.basisOneI

/-- This is literally the complex-coordinate isometry chosen by the geometry helper. -/
private def bCoordinates (N : Submodule ℝ E4) (b : OrthonormalBasis (Fin 2) ℝ N) :
    ℂ ≃L[ℝ] N :=
  (Complex.isometryOfOrthonormal b).toContinuousLinearEquiv

/-- The actual standard Plane-to-b equivalence. No orientation is put into its definition. -/
private def on2ToNormal (N : Submodule ℝ E4) (b : OrthonormalBasis (Fin 2) ℝ N) :
    Plane ≃L[ℝ] N :=
  c0.trans (bCoordinates N b)

private theorem on2ToNormal_apply_basis (N : Submodule ℝ E4)
    (b : OrthonormalBasis (Fin 2) ℝ N) (j : Fin 2) :
    on2ToNormal N b (stdPlaneBasis j) = b.toBasis j := by
  change Complex.isometryOfOrthonormal b (c0 (stdPlaneBasis j)) = b.toBasis j
  rw [c0_apply_basis]
  fin_cases j <;>
    simp [Complex.isometryOfOrthonormal_apply, Complex.coe_basisOneI]

/-- H = n^-1 composed with the actual standard Plane-to-b equivalence. -/
private def normalChange (N : Submodule ℝ E4) (n : Plane ≃L[ℝ] N)
    (b : OrthonormalBasis (Fin 2) ℝ N) : Plane ≃L[ℝ] Plane :=
  (on2ToNormal N b).trans n.symm

private theorem normalChange_det_pos (N : Submodule ℝ E4) (n : Plane ≃L[ℝ] N)
    (oN : Orientation ℝ N (Fin 2))
    (hn : (stdPlaneBasis.map n.toLinearEquiv).orientation = oN)
    (b : OrthonormalBasis (Fin 2) ℝ N) (hb : b.toBasis.orientation = oN) :
    0 < LinearMap.det (normalChange N n b).toLinearEquiv.toLinearMap := by
  have hcancel : (stdPlaneBasis.map n.toLinearEquiv).map n.toLinearEquiv.symm =
      stdPlaneBasis := by
    apply DFunLike.ext _ _
    intro j
    change n.symm (n (stdPlaneBasis j)) = stdPlaneBasis j
    exact n.symm_apply_apply _
  have htransport := congrArg (Orientation.map (Fin 2) n.toLinearEquiv.symm)
    (hn.trans hb.symm)
  rw [← Module.Basis.orientation_map, ← Module.Basis.orientation_map, hcancel] at htransport
  have hImage : stdPlaneBasis.map (normalChange N n b).toLinearEquiv =
      b.toBasis.map n.toLinearEquiv.symm := by
    apply DFunLike.ext _ _
    intro j
    change n.symm (on2ToNormal N b (stdPlaneBasis j)) = n.symm (b.toBasis j)
    rw [on2ToNormal_apply_basis]
  apply (stdPlaneBasis.orientation_comp_linearEquiv_eq_iff_det_pos
    (normalChange N n b).toLinearEquiv).mp
  rw [hImage]
  exact htransport.symm

/-- Exactly L z = c(n^-1((Complex.isometryOfOrthonormal b) z)). -/
private def actualNormalComplexMap (c : Plane ≃L[ℝ] ℂ) (N : Submodule ℝ E4)
    (n : Plane ≃L[ℝ] N) (b : OrthonormalBasis (Fin 2) ℝ N) : ℂ →L[ℝ] ℂ :=
  c.toContinuousLinearMap.comp
    (n.symm.toContinuousLinearMap.comp (bCoordinates N b).toContinuousLinearMap)

private theorem actualNormalComplexMap_apply (c : Plane ≃L[ℝ] ℂ)
    (N : Submodule ℝ E4) (n : Plane ≃L[ℝ] N)
    (b : OrthonormalBasis (Fin 2) ℝ N) (z : ℂ) :
    actualNormalComplexMap c N n b z =
      c (n.symm ((Complex.isometryOfOrthonormal b) z)) := rfl

private theorem actualNormalComplexMap_eq_conjugated (c : Plane ≃L[ℝ] ℂ)
    (N : Submodule ℝ E4) (n : Plane ≃L[ℝ] N)
    (b : OrthonormalBasis (Fin 2) ℝ N) :
    actualNormalComplexMap c N n b = c.toContinuousLinearMap.comp
      ((normalChange N n b).toContinuousLinearMap.comp c0.symm.toContinuousLinearMap) := by
  ext z
  change c (n.symm ((bCoordinates N b) z)) =
    c (n.symm ((bCoordinates N b) (c0 (c0.symm z))))
  rw [c0.apply_symm_apply]

private theorem realMatrix_eq_toMatrix (L : ℂ →L[ℝ] ℂ) :
    realMatrix L = LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L.toLinearMap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realMatrix, LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr,
      Complex.coe_basisOneI]

private theorem actualNormalComplexMap_matrix (c : Plane ≃L[ℝ] ℂ)
    (N : Submodule ℝ E4) (n : Plane ≃L[ℝ] N)
    (b : OrthonormalBasis (Fin 2) ℝ N) :
    LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (actualNormalComplexMap c N n b).toLinearMap =
      cMatrix c * LinearMap.toMatrix stdPlaneBasis stdPlaneBasis
        (normalChange N n b).toLinearEquiv.toLinearMap := by
  rw [actualNormalComplexMap_eq_conjugated]
  change LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (c.toLinearEquiv.toLinearMap.comp
        ((normalChange N n b).toLinearEquiv.toLinearMap.comp
          c0.symm.toLinearEquiv.toLinearMap)) = _
  rw [LinearMap.toMatrix_comp Complex.basisOneI stdPlaneBasis Complex.basisOneI,
    LinearMap.toMatrix_comp Complex.basisOneI stdPlaneBasis stdPlaneBasis,
    c0_symm_matrix, Matrix.mul_one]
  rfl

private theorem actualNormalComplexMap_det (c : Plane ≃L[ℝ] ℂ)
    (N : Submodule ℝ E4) (n : Plane ≃L[ℝ] N)
    (b : OrthonormalBasis (Fin 2) ℝ N) :
    (realMatrix (actualNormalComplexMap c N n b)).det =
      cDet c * LinearMap.det (normalChange N n b).toLinearEquiv.toLinearMap := by
  rw [realMatrix_eq_toMatrix, actualNormalComplexMap_matrix, Matrix.det_mul,
    LinearMap.det_toMatrix]
  rfl

private theorem actualNormalComplexMap_det_pos_iff (c : Plane ≃L[ℝ] ℂ)
    (N : Submodule ℝ E4) (n : Plane ≃L[ℝ] N)
    (oN : Orientation ℝ N (Fin 2))
    (hn : (stdPlaneBasis.map n.toLinearEquiv).orientation = oN)
    (b : OrthonormalBasis (Fin 2) ℝ N) (hb : b.toBasis.orientation = oN) :
    0 < (realMatrix (actualNormalComplexMap c N n b)).det ↔ 0 < cDet c := by
  have hH := normalChange_det_pos N n oN hn b hb
  rw [actualNormalComplexMap_det]
  constructor
  · intro hp
    by_contra hc
    exact (not_lt_of_ge
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc) hH.le)) hp
  · intro hc
    exact mul_pos hc hH

private theorem actualNormalComplexMap_det_neg_iff (c : Plane ≃L[ℝ] ℂ)
    (N : Submodule ℝ E4) (n : Plane ≃L[ℝ] N)
    (oN : Orientation ℝ N (Fin 2))
    (hn : (stdPlaneBasis.map n.toLinearEquiv).orientation = oN)
    (b : OrthonormalBasis (Fin 2) ℝ N) (hb : b.toBasis.orientation = oN) :
    (realMatrix (actualNormalComplexMap c N n b)).det < 0 ↔ cDet c < 0 := by
  have hH := normalChange_det_pos N n oN hn b hb
  rw [actualNormalComplexMap_det]
  constructor
  · intro hnL
    by_contra hc
    exact (not_lt_of_ge (mul_nonneg (le_of_not_gt hc) hH.le)) hnL
  · intro hc
    exact mul_neg_of_neg_of_pos hc hH

private theorem actualNormalComplexMap_det_pos_of_sign_one (c : Plane ≃L[ℝ] ℂ)
    (N : Submodule ℝ E4) (n : Plane ≃L[ℝ] N)
    (oN : Orientation ℝ N (Fin 2))
    (hn : (stdPlaneBasis.map n.toLinearEquiv).orientation = oN)
    (b : OrthonormalBasis (Fin 2) ℝ N) (hb : b.toBasis.orientation = oN)
    (hs : cSign c = 1) : 0 < (realMatrix (actualNormalComplexMap c N n b)).det :=
  (actualNormalComplexMap_det_pos_iff c N n oN hn b hb).2 (cDet_pos_of_sign_one c hs)

private theorem actualNormalComplexMap_det_neg_of_sign_neg_one (c : Plane ≃L[ℝ] ℂ)
    (N : Submodule ℝ E4) (n : Plane ≃L[ℝ] N)
    (oN : Orientation ℝ N (Fin 2))
    (hn : (stdPlaneBasis.map n.toLinearEquiv).orientation = oN)
    (b : OrthonormalBasis (Fin 2) ℝ N) (hb : b.toBasis.orientation = oN)
    (hs : cSign c = -1) : (realMatrix (actualNormalComplexMap c N n b)).det < 0 :=
  (actualNormalComplexMap_det_neg_iff c N n oN hn b hb).2 (cDet_neg_of_sign_neg_one c hs)
-- END integrated cross-basis sign fragment

private theorem actual_given_data_normal_meridian_sign
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    [IsManifold (𝓡 2) ∞ X] (i : X → SphereChart.E4)
    (hiSmooth : ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ i)
    (hiImm : ∀ p : X, Injective (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) i p))
    (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4) (c : Plane ≃L[ℝ] ℂ)
    (C : Set (OpenPartialHomeomorph X Plane))
    (hMax : C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ X)
    (A : ∀ p : X, LocalNormalChartData e i C p)
    (K : Set SphereChart.E4)
    (hZero : ∀ p : X, ∀ y ∈ (A p).E.source, y ∈ K ↔ ((A p).E y).2 = 0)
    (oN : (p : X) → Orientation ℝ (normalPlane X i p) (Fin 2))
    (quarterTurn : X → SphereChart.E4 →L[ℝ] SphereChart.E4)
    (R : C(Circle × normalTotalSpace X i, normalTotalSpace X i))
    (Ru : C(Circle × unitNormalTotalSpace X i, unitNormalTotalSpace X i))
    (hOrient : ∀ (p : X) (d : OpenPartialHomeomorph X Plane),
      d ∈ C → p ∈ d.source → ∀ b : Basis (Fin 2) ℝ (normalPlane X i p),
        b.orientation = oN p ↔ 0 < LinearMap.det
          (e.symm.toContinuousLinearMap.comp
            ((fderiv ℝ (fun z : Plane => i (d.symm z)) (d p)).comp
              (ContinuousLinearMap.fst ℝ Plane Plane) +
              (meridianColumns (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)).comp
                (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap)
    (hQuarter : ∀ (p : X) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p)),
      b.toBasis.orientation = oN p → quarterTurn p =
        InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
          InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4))
    (hR : ∀ (z : Circle) (v : normalTotalSpace X i),
      (R (z,v)).val.2 = (z : ℂ).re • v.val.2 +
        (z : ℂ).im • quarterTurn v.val.1 v.val.2)
    (hRu : ∀ (z : Circle) (v : unitNormalTotalSpace X i),
      (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 +
        (z : ℂ).im • quarterTurn v.val.1 v.val.2)
    (mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ K}) →ₗ[ℤ] ℤ)
    (F : C(ULift.{u} {x : SphereChart.E4 // x ∉ K}, AddCircle (1 : ℝ)))
    (hAll : ∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
      (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
        Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ))
    (hPhysical : ∀ (p : X) (a : Plane) (D : ProductBallData c (A p).E a),
      mu (((H1ZFunctor.{u}).map (TopCat.ofHom
        (globalPuncturedPatchInclusion.{u} c (A p).E K a D))).hom
          (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E K (hZero p) a D))) = 1) :
(cDet c) ≠ 0 ∧ ((cSign c) = 1 ∨ (cSign c) = -1) ∧
∃ (muG : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ K}) →ₗ[ℤ] ℤ)
  (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ K}, AddCircle (1 : ℝ))),
  (∀ y, G y = (cSign c) • F y) ∧
  (∀ z, muG z = (cSign c) * mu z) ∧
  LinearMap.ker muG = LinearMap.ker mu ∧
  (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
    (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
      Gamma 1 - Gamma 0 = (muG (loopClassZ gamma) : ℝ)) ∧
  ∀ (p : X) (D : ProductBallData c (A p).E (0 : Plane)),
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (b : OrthonormalBasis (Fin 2) ℝ (normalPlane X i p)),
        b.toBasis.orientation = oN p →
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ nu : C(Circle, PuncturedPatch c (A p).E K (0 : Plane) D),
            (∀ z : Circle, (nu z).val = i p + ε •
              ((z : ℂ).re • (b 0 : SphereChart.E4) +
                (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
            quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) ∧
            ∃ v0 : unitNormalTotalSpace X i,
              v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
              (∀ z : Circle,
                (nu z).val = i p + ε • (Ru (z,v0)).val.2 ∧
                (nu z).val = i p + ε •
                  (R (z,⟨v0.val,v0.property.1⟩)).val.2) ∧
            let localGamma := (positiveLoop.map nu.continuous).map
              (continuous_uliftUp (X := PuncturedPatch c (A p).E K (0 : Plane) D))
            let gamma := localGamma.map
              (globalPuncturedPatchInclusion.{u} c (A p).E K (0 : Plane) D).continuous
            loopClassZ localGamma = (cSign c) • loopClassZ
              (liftedPatchPositiveLoop.{u} c (A p).E K (hZero p) (0 : Plane) D) ∧
            mu (loopClassZ gamma) = (cSign c) ∧ muG (loopClassZ gamma) = 1 ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = ((cSign c) : ℝ)) ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
                Gamma 1 - Gamma 0 = 1) := by
  classical
  have hSign : cSign c = 1 ∨ cSign c = -1 := cSign_cases c
  obtain ⟨muG,G,hmuG,hG,hKer,hGAll,hIntrinsic⟩ :=
    exists_signScaled_circle_periods (cSign c) hSign mu F hAll
  refine ⟨cDet_ne_zero c,hSign,muG,G,hG,hmuG,hKer,hGAll,?_⟩
  intro p D
  obtain ⟨n,hn,ε0,hε0,hCircles⟩ :=
    actualNormalEquiv_and_uniformMetricCircles X i hiSmooth hiImm e C hMax p
      (A p) c K (hZero p) D
  have hnOrient : (stdPlaneBasis.map n.toLinearEquiv).orientation = oN p := by
    simpa only [meridianCoordinateBasis, meridianPlaneBasis, stdPlaneBasis] using
      (meridianCoordinateBasis_positive X i hiSmooth e C hMax p (A p) n hn
        (oN p) (hOrient p))
  refine ⟨ε0,hε0,?_⟩
  intro b hb ε hε hεsmall
  obtain ⟨nu,hnu,hCoordinate⟩ := hCircles ε hε hεsmall b
  let L : ℂ →L[ℝ] ℂ := actualNormalComplexMap c (normalPlane X i p) n b
  have hMap : metricNormalComplexLinearMap i p n c b = L := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hL : (realMatrix L).det ≠ 0 := by
    change (realMatrix (actualNormalComplexMap c (normalPlane X i p) n b)).det ≠ 0
    rw [actualNormalComplexMap_det]
    exact mul_ne_zero (cDet_ne_zero c)
      (ne_of_gt (normalChange_det_pos (normalPlane X i p) n (oN p) hnOrient b hb))
  have hLSign : (if 0 < (realMatrix L).det then (1 : ℤ) else -1) = cSign c := by
    change (if 0 < (realMatrix (actualNormalComplexMap c (normalPlane X i p) n b)).det
      then (1 : ℤ) else -1) = _
    have hiff := actualNormalComplexMap_det_pos_iff c (normalPlane X i p) n (oN p)
      hnOrient b hb
    by_cases hc : 0 < cDet c
    · have hp := hiff.mpr hc
      simp [cSign, hc, hp]
    · have hp : ¬ 0 < (realMatrix (actualNormalComplexMap c (normalPlane X i p) n b)).det :=
        fun h => hc (hiff.mp h)
      simp [cSign, hc, hp]
  have hCoordinate' : ∀ z : Circle, c (((A p).E (nu z).val).2) = ε • L (z : ℂ) := by
    intro z
    rw [hCoordinate z, Complex.real_smul, hMap]
  have hClass : loopClassZ ((positiveLoop.map nu.continuous).map
      (continuous_uliftUp (X := PuncturedPatch c (A p).E K 0 D))) =
        cSign c • loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E K (hZero p) 0 D) := by
    simpa only [hLSign] using
      (m353_actual_patch_linear_circle_class.{u} c (A p).E K (hZero p) 0 D
        nu L hL ε hε hCoordinate')
  have hMu := meridian_push_signed_class.{u} c (A p).E K (hZero p) 0 D mu
    (cSign c) nu (hPhysical p 0 D) hClass
  let localGamma := (positiveLoop.map nu.continuous).map
    (continuous_uliftUp (X := PuncturedPatch c (A p).E K 0 D))
  let gamma := localGamma.map (globalPuncturedPatchInclusion.{u} c (A p).E K 0 D).continuous
  have hMu' : mu (loopClassZ gamma) = cSign c := hMu
  have hAux := hIntrinsic _ gamma hMu'
  have hQB0 : quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) :=
    meridian_quarterTurn_basis_zero (normalPlane X i p) b (quarterTurn p) (hQuarter p b hb)
  obtain ⟨v0,hvBase,hvVec,hOrbit⟩ := meridian_same_action_orbit X i p b
    quarterTurn R Ru hQB0 hR hRu ε (fun z => (nu z).val) hnu
  exact ⟨nu,hnu,hQB0,v0,hvBase,hvVec,hOrbit,hClass,hMu',hAux.1,hAux.2.1,hAux.2.2⟩


/-- SAME M347 witnesses and all fourteen action conclusions retain the actual arbitrary-c sign bridge. -/
theorem ball_safe_packet_actual_normal_meridian_sign :
∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
          (c : Plane ≃L[ℝ] ℂ)
          (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
          (w : ClassicalSliceWitness.{u} (targetKnot m))
          (P : BallSafeChosenPacket m hm h2 w),
          ∃ cSigma : ChartedSpace Plane P.Sigma,
            letI : ChartedSpace Plane P.Sigma := cSigma
            ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
              letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
              ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
              (∀ p : P.Sigma, Injective
                (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
              ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
                (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
                (∀ d1 ∈ C, ∀ d2 ∈ C,
                  ∀ y ∈ (d1.symm.trans d2).source,
                    0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
                ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
                  ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                      y ∈ P.K ↔ ((A p).E y).2 = 0,
                    (∀ p q : P.Sigma,
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                        (hZero q) (fun _ hx => hx.2) =
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                        (hZero p) (fun _ hx => hx.1)) ∧
                    ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                      ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
(
(((∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                                              (gamma : Path x x) (Gamma : C(I, ℝ)),
                                              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                                              Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) ∧
                                            ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                                              mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                                                  (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                                                (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                                              let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                                                (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                                              ∀ (r : ℝ) (hr : F (gamma 0) = (r : AddCircle (1 : ℝ))),
                                                let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
                                                  (F.comp gamma.toContinuousMap) r hr
                                                Gamma 0 = r ∧
                                                  (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) ∧
                                                  Gamma 1 - r = 1) ∧
                        ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                          let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
                            (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
                              ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
                                (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
                          ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
                            ∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
                              (h y : AddCircle (1 : ℝ)) =
                                F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
(∀ p : P.Sigma, Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2) ∧
(∀ p : P.Sigma, (normalProjector P.Sigma P.iSigma p).range =
  normalPlane P.Sigma P.iSigma p) ∧
Continuous (fun p : P.Sigma => normalProjector P.Sigma P.iSigma p) ∧
∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
  let T : Type := ↥(Metric.ball a D.ρ)
  let R : Type := BoundedRadius D.η
  let r0 : R := ⟨D.η / 2, by constructor <;> linarith [D.normal_positive]⟩
  let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
      ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
        (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
  ∃ J : ((T × R) × AddCircle (1 : ℝ)) ≃ₜ
      ULift.{u} (PuncturedPatch c (A p).E P.K a D),
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)),
      J (b,z) = ULift.up
        ((puncturedPatchHomeomorph c (A p).E P.K (hZero p) a D).symm
          (b.1,(puncturedDiskPolar D.η).symm
            ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) z,b.2)))) ∧
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)), theta (J (b,z)) = z) ∧
    ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
      (∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
        (h y : AddCircle (1 : ℝ)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
      ∃ k : C(T, ℝ),
        (∀ v : T, k v = h (J ((v,r0),0))) ∧
      (∀ v : T, (k v : AddCircle (1 : ℝ)) =
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
      (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
          (F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) =
            ((h (J ((v,r),z)) - k v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∃ H : C(I × ((T × R) × AddCircle (1 : ℝ)), AddCircle (1 : ℝ)),
        (∀ (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (t,((v,r),z)) =
            F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
              (((t : ℝ) * (h (J ((v,r),z)) - k v) : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ (b : T × R) (z : AddCircle (1 : ℝ)), H (0,(b,z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J (b,z)))) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)), H (1,((v,r),z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ))) ∧
        (∀ (t : I) (v : T), H (t,((v,r0),0)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
        (∀ (v : T) (r : R) (z w : AddCircle (1 : ℝ)),
          H (1,((v,r),z+w)) = H (1,((v,r),z)) + w) ∧
        (∀ (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r1),z)) = H (1,((v,r2),z)))
) ∧
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph P.Sigma Plane → P.Sigma →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => P.iSigma (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : P.Sigma) → Orientation ℝ (normalPlane P.Sigma P.iSigma p) (Fin 2))
    (quarterTurn : P.Sigma → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (R : C(Circle × normalTotalSpace P.Sigma P.iSigma, normalTotalSpace P.Sigma P.iSigma))
    (Ru : C(Circle × unitNormalTotalSpace P.Sigma P.iSigma, unitNormalTotalSpace P.Sigma P.iSigma)),
(Continuous quarterTurn ∧
  (∀ (p : P.Sigma) (d : OpenPartialHomeomorph P.Sigma Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : P.Sigma) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
    b.toBasis.orientation = oN p →
      quarterTurn p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : P.Sigma, (quarterTurn p).comp (quarterTurn p) = -(normalProjector P.Sigma P.iSigma p) ∧
    (quarterTurn p).range = normalPlane P.Sigma P.iSigma p ∧
    (∀ v ∈ tangentPlane P.Sigma P.iSigma p, quarterTurn p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪quarterTurn p v,w⟫_ℝ = -⟪v,quarterTurn p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane P.Sigma P.iSigma p, ‖quarterTurn p v‖ = ‖v‖)) ∧
  (∀ (z : Circle) (v : normalTotalSpace P.Sigma P.iSigma),
    normalProjection P.Sigma P.iSigma (R (z,v)) = normalProjection P.Sigma P.iSigma v ∧
    (R (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    ‖(R (z,v)).val.2‖ = ‖v.val.2‖) ∧
  (∀ v : normalTotalSpace P.Sigma P.iSigma, R (1,v) = v) ∧
  (∀ (z w : Circle) (v : normalTotalSpace P.Sigma P.iSigma), R (z*w,v) = R (z,R (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : normalTotalSpace P.Sigma P.iSigma => R (z,v))) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma (Ru (z,v)) = unitNormalProjection P.Sigma P.iSigma v ∧
    (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    R (z,⟨v.val,v.property.1⟩) = ⟨(Ru (z,v)).val,(Ru (z,v)).property.1⟩) ∧
  (∀ v : unitNormalTotalSpace P.Sigma P.iSigma, Ru (1,v) = v) ∧
  (∀ (z w : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z*w,v) = Ru (z,Ru (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : unitNormalTotalSpace P.Sigma P.iSigma => Ru (z,v))) ∧
  (∀ (v w : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma v = unitNormalProjection P.Sigma P.iSigma w →
      ∃! z : Circle, Ru (z,v) = w) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z,v) = v ↔ z = 1)) ∧
let cMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    Complex.basisOneI c.toLinearEquiv.toLinearMap
let δc : ℝ := cMatrix.det
let «σ» : ℤ := if 0 < δc then 1 else -1
δc ≠ 0 ∧ («σ» = 1 ∨ «σ» = -1) ∧
∃ (muG : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ)
  (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ))),
  (∀ y, G y = «σ» • F y) ∧
  (∀ z, muG z = «σ» * mu z) ∧
  LinearMap.ker muG = LinearMap.ker mu ∧
  (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
    (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
      Gamma 1 - Gamma 0 = (muG (loopClassZ gamma) : ℝ)) ∧
  ∀ (p : P.Sigma) (D : ProductBallData c (A p).E (0 : Plane)),
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
        b.toBasis.orientation = oN p →
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ nu : C(Circle, PuncturedPatch c (A p).E P.K (0 : Plane) D),
            (∀ z : Circle, (nu z).val = P.iSigma p + ε •
              ((z : ℂ).re • (b 0 : SphereChart.E4) +
                (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
            quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) ∧
            ∃ v0 : unitNormalTotalSpace P.Sigma P.iSigma,
              v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
              (∀ z : Circle,
                (nu z).val = P.iSigma p + ε • (Ru (z,v0)).val.2 ∧
                (nu z).val = P.iSigma p + ε •
                  (R (z,⟨v0.val,v0.property.1⟩)).val.2) ∧
            let localGamma := (positiveLoop.map nu.continuous).map
              (continuous_uliftUp (X := PuncturedPatch c (A p).E P.K (0 : Plane) D))
            let gamma := localGamma.map
              (globalPuncturedPatchInclusion.{u} c (A p).E P.K (0 : Plane) D).continuous
            loopClassZ localGamma = «σ» • loopClassZ
              (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) (0 : Plane) D) ∧
            mu (loopClassZ gamma) = «σ» ∧ muG (loopClassZ gamma) = 1 ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = («σ» : ℝ)) ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
                Gamma 1 - Gamma 0 = 1) := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
      hOriginal,hAction⟩ :=
    Task0304ActualPacketNormalCircleAction.ball_safe_packet_actual_normal_circle_action
      e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  dsimp only at hAction
  obtain ⟨oN,quarterTurn,R,Ru,hAction⟩ := hAction
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
    hOriginal,?_⟩
  dsimp only
  refine ⟨oN,quarterTurn,R,Ru,hAction,?_⟩
  have hOrient := hAction.2.1
  have hQuarter := hAction.2.2.1
  have hRBlock := hAction.2.2.2.2.1
  have hRuBlock := hAction.2.2.2.2.2.2.2.2.1
  have hAll := hOriginal.1.1.1
  have hPhysical := hOriginal.1.1.2
  simpa only [cDet, cMatrix, cSign, stdPlaneBasis] using
    (actual_given_data_normal_meridian_sign P.Sigma P.iSigma hiSmooth hiImm e c C hMax
      A P.K hZero oN quarterTurn R Ru hOrient hQuarter
      (fun z v => (hRBlock z v).2.1) (fun z v => (hRuBlock z v).2.1)
      mu F hAll (fun p a D => (hPhysical p a D).1))


end KnotHolonomy.ProofExecution20261021.Task0304ActualNormalMeridianSign
