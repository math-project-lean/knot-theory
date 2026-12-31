import KnotHolonomy.ProofExecution20261113.OriginalNormalPolarCoefficientsUnderVariableRotation
import KnotHolonomy.ProofExecution20261113.OriginalNormalAngularCoefficientsAreSmoothInSurfaceCharts
import KnotHolonomy.ProofExecution20261113.OriginalAngularCoordinatesRotateOnOverlapsAndEnds

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open CompletionNormalQuotientTransport CompletionNormalQuotientTopology
open CompletionNormalQuotientLocalFactory CompletionNormalQuotientTrivialization
open CompletionNormalFiberBundle CompletionNormalVectorBundle
open CompletionOrientedNormalFrame CompletionRelativeNormalMetric
open CompletionMetricCompatibleNormalConnection CompletionNativeEndNormalMetric
open OriginalNormalPolarCoefficientsUnderVariableRotation
open OriginalNormalAngularCoefficientsAreSmoothInSurfaceCharts
open OriginalAngularCoordinatesRotateOnOverlapsAndEnds

namespace KnotHolonomy.ProofExecution20261113.OriginalAngularFormAgreesAcrossFramesAndEnds

-- The chart comparison uses the fixed ASD projection. Its coordinates
-- are the third and fourth coordinates in their original order.
private theorem projectionComponents (z : Model 4) :
    ASDGeometry.normalProjection z 0 = z 2 ∧
    ASDGeometry.normalProjection z 1 = z 3 := by
  simp [ASDGeometry.normalProjection, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left]

private theorem projectedRotation (z y : Model 4) (T : Model 2 → Model 2)
    (u v : ℝ)
    (ht : ∀ w : Model 2, T w 0 = u * w 0 - v * w 1 ∧
      T w 1 = v * w 0 + u * w 1)
    (he : ASDGeometry.normalProjection z = T (ASDGeometry.normalProjection y)) :
    z 2 = u * y 2 - v * y 3 ∧ z 3 = v * y 2 + u * y 3 := by
  have h := ht (ASDGeometry.normalProjection y)
  rw [← he, (projectionComponents z).1, (projectionComponents z).2,
    (projectionComponents y).1, (projectionComponents y).2] at h
  exact h

section Pullback

variable {E H P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace P] [ChartedSpace H P]

-- A scalar on a manifold has a vector-valued derivative mvfderiv.
-- Evaluate its composite at the vector represented by w in the model,
-- using the very same tangent-space identification as coneTensor.
private theorem scalarPullback (I : ModelWithCorners ℝ E H)
    (x : Model 4) (p : Model 4 → P) (u : P → ℝ)
    (hp : MDifferentiableAt 𝓘(ℝ, Model 4) I p x)
    (hu : MDifferentiableAt I 𝓘(ℝ, ℝ) u (p x)) :
    DifferentiableAt ℝ (u ∘ p) x ∧
    ∀ w : Model 4,
      fderiv ℝ (u ∘ p) x w = mvfderiv I u (p x)
        (mfderiv 𝓘(ℝ, Model 4) I p x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)) := by
  refine ⟨mdifferentiableAt_iff_differentiableAt.mp (hu.comp x hp), ?_⟩
  intro w
  have h := mvfderiv_comp_apply x hu hp
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
  rw [mvfderiv_eq_fderiv] at h
  exact h

-- The rotation formulas only hold inside the frame domain. Obtain
-- the germ at x by continuity of p rather than assuming a global lift.
private theorem rotationGerm
    (S : Set P) (x : Model 4) (f g : Model 4 → Model 4) (p : Model 4 → P)
    (u v : P → ℝ) (T : P → Model 2 → Model 2)
    (ho : IsOpen S) (hx : p x ∈ S) (hp : ContinuousAt p x)
    (hn : ∀ z ∈ S, u z ^ 2 + v z ^ 2 = 1)
    (ht : ∀ z ∈ S, ∀ w : Model 2,
      T z w 0 = u z * w 0 - v z * w 1 ∧ T z w 1 = v z * w 0 + u z * w 1)
    (he : ∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
      T (p y) (ASDGeometry.normalProjection (g y))) :
    ∀ᶠ y in 𝓝 x, (u ∘ p) y ^ 2 + (v ∘ p) y ^ 2 = 1 ∧
      f y 2 = (u ∘ p) y * g y 2 - (v ∘ p) y * g y 3 ∧
      f y 3 = (v ∘ p) y * g y 2 + (u ∘ p) y * g y 3 := by
  have hm : ∀ᶠ y in 𝓝 x, p y ∈ S := hp (ho.mem_nhds hx)
  filter_upwards [hm, he] with y hy hey
  exact ⟨hn (p y) hy, projectedRotation (f y) (g y) (T (p y))
    (u (p y)) (v (p y)) (ht (p y) hy) hey⟩

-- Both kinds of overlap are pulled back to the four-dimensional model
-- before using the polar derivative. The entry derivatives in the
-- result are evaluated at the actual tangent vector on P.
private theorem pullRotation (I : ModelWithCorners ℝ E H)
    (S : Set P) (x : Model 4) (f g : Model 4 → Model 4) (p : Model 4 → P)
    (u v : P → ℝ) (T : P → Model 2 → Model 2)
    (ho : IsOpen S) (hx : p x ∈ S)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hp : MDifferentiableAt 𝓘(ℝ, Model 4) I p x)
    (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u S)
    (hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v S)
    (hn : ∀ z ∈ S, u z ^ 2 + v z ^ 2 = 1)
    (ht : ∀ z ∈ S, ∀ w : Model 2,
      T z w 0 = u z * w 0 - v z * w 1 ∧ T z w 1 = v z * w 0 + u z * w 1)
    (he : ∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
      T (p y) (ASDGeometry.normalProjection (g y))) :
    ASDGeometry.normalRadius (f x) = ASDGeometry.normalRadius (g x) ∧
    ∀ w : Model 4,
      ASDGeometry.radialCoefficient (f x) (fderiv ℝ f x w) =
        ASDGeometry.radialCoefficient (g x) (fderiv ℝ g x w) ∧
      (¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
        let X := mfderiv 𝓘(ℝ, Model 4) I p x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
        ASDGeometry.angularCoefficient (f x) (fderiv ℝ f x w) =
          ASDGeometry.angularCoefficient (g x) (fderiv ℝ g x w) +
            (u (p x) * mvfderiv I v (p x) X - v (p x) * mvfderiv I u (p x) X)) := by
  have hu' := (hu.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  have hv' := (hv.contMDiffAt (ho.mem_nhds hx)).mdifferentiableAt (by simp)
  obtain ⟨hdu, hU⟩ := scalarPullback I x p u hp hu'
  obtain ⟨hdv, hV⟩ := scalarPullback I x p v hp hv'
  have h := rotationGerm S x f g p u v T ho hx hp.continuousAt hn ht he
  obtain ⟨hr, hw⟩ := normalPolarCoefficients x f g (u ∘ p) (v ∘ p) hf hg hdu hdv h
  refine ⟨hr, ?_⟩
  intro w
  refine ⟨(hw w).1, ?_⟩
  intro haxis
  have ha := (hw w).2 haxis
  rw [hV w, hU w, add_sub_assoc] at ha
  exact ha

end Pullback

-- The connection form in the second frame includes precisely the
-- same signed cross term as the angle in the first frame.
private theorem combineOverlap {A B a b m n : ℝ}
    (hθ : A = B + (m - n)) (hα : b = a + m - n) :
    A + a = B + b := by
  rw [hθ, hα]
  ring

set_option maxHeartbeats 600000 in
private theorem onOverlap :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let _Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let U := localBaseSet d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  ∀ (a b : Completion.Surface d) (x : Model 4) (f g : Model 4 → Model 4)
      (p : Model 4 → Completion.Surface d),
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 2) p x → p x ∈ U a ∩ U b →
    (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
      normalCoordinates d a (p y) (normalVector d b (p y) (ASDGeometry.normalProjection (g y)))) →
    ASDGeometry.normalRadius (f x) = ASDGeometry.normalRadius (g x) ∧
    ∀ w : Model 4,
      ASDGeometry.radialCoefficient (f x) (fderiv ℝ f x w) =
        ASDGeometry.radialCoefficient (g x) (fderiv ℝ g x w) ∧
      (¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
        let X := mfderiv 𝓘(ℝ, Model 4) (𝓡 2) p x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
        ASDGeometry.angularCoefficient (f x) (fderiv ℝ f x w) + α a (p x) X =
          ASDGeometry.angularCoefficient (g x) (fderiv ℝ g x w) + α b (p x) X) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro a b x f g p hf hg hp hx he
  let S := localBaseSet d a ∩ localBaseSet d b
  let u := fun z => frameTransition d a b z 0 0
  let v := fun z => frameTransition d a b z 1 0
  let T := fun (z : Completion.Surface d) (w : Model 2) =>
    normalCoordinates d a z (normalVector d b z w)
  have ho : IsOpen S := (localBaseSet_isOpen d a).inter (localBaseSet_isOpen d b)
  have hframe := frameTransition_spec d a b
  have hn : ∀ z ∈ S, u z ^ 2 + v z ^ 2 = 1 := by
    intro z hz
    exact (hframe.2 z hz).2.2.2.2
  have ht : ∀ z ∈ S, ∀ w : Model 2,
      T z w 0 = u z * w 0 - v z * w 1 ∧ T z w 1 = v z * w 0 + u z * w 1 := by
    intro z hz w
    have h := (angularCoordinates d).2.1 a b z hz w
    exact ⟨h.1, h.2.1⟩
  have hrot := pullRotation (𝓡 2) S x f g p u v T ho hx hf hg hp
    (hframe.1 0 0) (hframe.1 1 0) hn ht he
  refine ⟨hrot.1, ?_⟩
  intro w
  refine ⟨(hrot.2 w).1, ?_⟩
  intro haxis
  let X := mfderiv 𝓘(ℝ, Model 4) (𝓡 2) p x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
  have hconn :=
    (normal_angular_coefficients_are_smooth_in_surface_charts d).2.2 a b (p x) hx X
  exact combineOverlap ((hrot.2 w).2 haxis) hconn.2.2

-- The end frame is fixed in its native trivialization. Its angular
-- correction is zero, so the whole cross term becomes the single
-- connection coefficient in the surface chart.
set_option maxHeartbeats 600000 in
private theorem onNativeEnd :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let _Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let U := localBaseSet d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  ∀ (a : Completion.Surface d) (e : Bool) (x : Model 4) (f g : Model 4 → Model 4)
      (p : Model 4 → Circle × Completion.PositiveTime),
    let s := endSurface d e ∘ p
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x → s x ∈ U a →
    (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
      (endNormalFrame d e (p y)).symm (normalVector d a (s y) (ASDGeometry.normalProjection (g y)))) →
    ASDGeometry.normalRadius (f x) = ASDGeometry.normalRadius (g x) ∧
    ∀ w : Model 4,
      ASDGeometry.radialCoefficient (f x) (fderiv ℝ f x w) =
        ASDGeometry.radialCoefficient (g x) (fderiv ℝ g x w) ∧
      (¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
        let X := mfderiv 𝓘(ℝ, Model 4) (𝓡 2) s x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
        ASDGeometry.angularCoefficient (f x) (fderiv ℝ f x w) =
          ASDGeometry.angularCoefficient (g x) (fderiv ℝ g x w) + α a (s x) X) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  let := G.ambientCharts; let := G.ambientManifold
  let := G.surfaceCharts; let := G.surfaceManifold
  let := G.surfaceT2; let := G.surfaceSecondCountable
  let := normalFiberBundle d
  let := normalVectorBundle d
  dsimp only
  intro a e x f g p hf hg hp hx he
  let S := (endSurface d e) ⁻¹' localBaseSet d a
  let u := fun z => nativeTransition d a e z 0 0
  let v := fun z => nativeTransition d a e z 1 0
  let T := fun (z : Circle × Completion.PositiveTime) (w : Model 2) =>
    (endNormalFrame d e z).symm (normalVector d a (endSurface d e z) w)
  have hs := endSurface_smooth d e
  have ho : IsOpen S := (localBaseSet_isOpen d a).preimage hs.continuous
  have hframe := nativeTransition_spec d a e
  have hn : ∀ z ∈ S, u z ^ 2 + v z ^ 2 = 1 := by
    intro z hz
    exact (hframe.2 z hz).2.2.2.2
  have ht : ∀ z ∈ S, ∀ w : Model 2,
      T z w 0 = u z * w 0 - v z * w 1 ∧ T z w 1 = v z * w 0 + u z * w 1 := by
    intro z hz w
    have h := (angularCoordinates d).2.2 a e z hz w
    exact ⟨h.1, h.2.1⟩
  have hrot := pullRotation Completion.surfaceEndModel S x f g p u v T
    ho hx hf hg hp (hframe.1 0 0) (hframe.1 1 0) hn ht he
  refine ⟨hrot.1, ?_⟩
  intro w
  refine ⟨(hrot.2 w).1, ?_⟩
  intro haxis
  let W := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w
  let X := mfderiv 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x W
  have hconn := (angularCoordinates d).1 a e (p x) hx X
  have hd : MDifferentiableAt Completion.surfaceEndModel (𝓡 2)
      (endSurface d e) (p x) := (hs (p x)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp_apply x hd hp W
  have hθ := (hrot.2 w).2 haxis
  dsimp only at hθ ⊢
  rw [hchain]
  exact hθ.trans (congrArg (fun t : ℝ =>
    ASDGeometry.angularCoefficient (g x) (fderiv ℝ g x w) + t) hconn.symm)

set_option maxHeartbeats 600000 in
theorem angularFormAgrees :
∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let _Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let U := localBaseSet d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  (∀ (a b : Completion.Surface d) (x : Model 4) (f g : Model 4 → Model 4)
      (p : Model 4 → Completion.Surface d),
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 2) p x → p x ∈ U a ∩ U b →
    (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
      normalCoordinates d a (p y) (normalVector d b (p y) (ASDGeometry.normalProjection (g y)))) →
    ASDGeometry.normalRadius (f x) = ASDGeometry.normalRadius (g x) ∧
    ∀ w : Model 4,
      ASDGeometry.radialCoefficient (f x) (fderiv ℝ f x w) =
        ASDGeometry.radialCoefficient (g x) (fderiv ℝ g x w) ∧
      (¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
        let X := mfderiv 𝓘(ℝ, Model 4) (𝓡 2) p x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
        ASDGeometry.angularCoefficient (f x) (fderiv ℝ f x w) + α a (p x) X =
          ASDGeometry.angularCoefficient (g x) (fderiv ℝ g x w) + α b (p x) X)) ∧
  ∀ (a : Completion.Surface d) (e : Bool) (x : Model 4) (f g : Model 4 → Model 4)
      (p : Model 4 → Circle × Completion.PositiveTime),
    let s := endSurface d e ∘ p
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x → s x ∈ U a →
    (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
      (endNormalFrame d e (p y)).symm (normalVector d a (s y) (ASDGeometry.normalProjection (g y)))) →
    ASDGeometry.normalRadius (f x) = ASDGeometry.normalRadius (g x) ∧
    ∀ w : Model 4,
      ASDGeometry.radialCoefficient (f x) (fderiv ℝ f x w) =
        ASDGeometry.radialCoefficient (g x) (fderiv ℝ g x w) ∧
      (¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
        let X := mfderiv 𝓘(ℝ, Model 4) (𝓡 2) s x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
        ASDGeometry.angularCoefficient (f x) (fderiv ℝ f x w) =
          ASDGeometry.angularCoefficient (g x) (fderiv ℝ g x w) + α a (s x) X) := by
  intro K d
  exact ⟨onOverlap d, onNativeEnd d⟩

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K),
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  let _Q := CompletedNormalFiber d
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := normalFiberBundle d
  letI := normalVectorBundle d
  let D := metricNormalConnection d
  let F := orientedNormalFrame d
  let U := localBaseSet d
  let α := fun a p : Completion.Surface d =>
    (relativeInnerCLM d p (F a 1 p)).comp (D (F a 0) p)
  (∀ (a b : Completion.Surface d) (x : Model 4) (f g : Model 4 → Model 4)
      (p : Model 4 → Completion.Surface d),
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
    MDifferentiableAt 𝓘(ℝ, Model 4) (𝓡 2) p x → p x ∈ U a ∩ U b →
    (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
      normalCoordinates d a (p y) (normalVector d b (p y) (ASDGeometry.normalProjection (g y)))) →
    ASDGeometry.normalRadius (f x) = ASDGeometry.normalRadius (g x) ∧
    ∀ w : Model 4,
      ASDGeometry.radialCoefficient (f x) (fderiv ℝ f x w) =
        ASDGeometry.radialCoefficient (g x) (fderiv ℝ g x w) ∧
      (¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
        let X := mfderiv 𝓘(ℝ, Model 4) (𝓡 2) p x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
        ASDGeometry.angularCoefficient (f x) (fderiv ℝ f x w) + α a (p x) X =
          ASDGeometry.angularCoefficient (g x) (fderiv ℝ g x w) + α b (p x) X)) ∧
  ∀ (a : Completion.Surface d) (e : Bool) (x : Model 4) (f g : Model 4 → Model 4)
      (p : Model 4 → Circle × Completion.PositiveTime),
    let s := endSurface d e ∘ p
    DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
    MDifferentiableAt 𝓘(ℝ, Model 4) Completion.surfaceEndModel p x → s x ∈ U a →
    (∀ᶠ y in 𝓝 x, ASDGeometry.normalProjection (f y) =
      (endNormalFrame d e (p y)).symm (normalVector d a (s y) (ASDGeometry.normalProjection (g y)))) →
    ASDGeometry.normalRadius (f x) = ASDGeometry.normalRadius (g x) ∧
    ∀ w : Model 4,
      ASDGeometry.radialCoefficient (f x) (fderiv ℝ f x w) =
        ASDGeometry.radialCoefficient (g x) (fderiv ℝ g x w) ∧
      (¬ ((g x) 2 = 0 ∧ (g x) 3 = 0) →
        let X := mfderiv 𝓘(ℝ, Model 4) (𝓡 2) s x
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm w)
        ASDGeometry.angularCoefficient (f x) (fderiv ℝ f x w) =
          ASDGeometry.angularCoefficient (g x) (fderiv ℝ g x w) + α a (s x) X) := angularFormAgrees

end KnotHolonomy.ProofExecution20261113.OriginalAngularFormAgreesAcrossFramesAndEnds
