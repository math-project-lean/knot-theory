import KnotHolonomy.ContractRevision20261109.SourceNormalDeckAction
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita

/-! Literal pointwise descent of the original equivariant full normal
tensor. The true cover fiber, original tangent differential and original
fiber isometry give sheet independence and support. No regularity or
completion property is presumed. -/
noncomputable section
set_option autoImplicit false
namespace KnotHolonomy.ContractRevision20261109.SourceDependentSectionDescent
universe u v w
variable {X : Type u} {Y : Type v} {V : X → Type w} [∀ x, Zero (V x)]

private theorem transport_section (F : ∀ x, V x) {x y : X} (h : x = y) :
    (h ▸ F x) = F y := by cases h; rfl

private theorem transport_cancel {x y : X} (h : x = y) (a : V x) :
    (h.symm ▸ (h ▸ a)) = a := by cases h; rfl

private theorem transport_zero {x y : X} (h : x = y) :
    (h ▸ (0 : V x)) = (0 : V y) := by cases h; rfl

def sectionDescent (π : Y → X) (f : ∀ y, V (π y)) (x : X) : V x := by
  classical
  exact if h : ∃ y, π y = x then (Classical.choose_spec h) ▸ f (Classical.choose h) else 0

theorem sectionDescent_at_chosen (π : Y → X) (f : ∀ y, V (π y))
    (x : X) (h : ∃ y, π y = x) :
    sectionDescent π f (π (Classical.choose h)) = f (Classical.choose h) := by
  classical
  have he : π (Classical.choose h) = x := Classical.choose_spec h
  have hx : sectionDescent π f x = he ▸ f (Classical.choose h) := by
    simp only [sectionDescent,dif_pos h]
  calc
    sectionDescent π f (π (Classical.choose h)) = he.symm ▸ sectionDescent π f x :=
      (transport_section (sectionDescent π f) he.symm).symm
    _ = he.symm ▸ (he ▸ f (Classical.choose h)) := by rw [hx]
    _ = f (Classical.choose h) := transport_cancel (V := V) he _

theorem sectionDescent_zero (π : Y → X) (f : ∀ y, V (π y)) (x : X)
    (hf : ∀ y, π y = x → f y = 0) : sectionDescent π f x = 0 := by
  classical
  by_cases h : ∃ y, π y = x
  · simp only [sectionDescent,dif_pos h,hf (Classical.choose h) (Classical.choose_spec h)]
    exact transport_zero (V := V) (Classical.choose_spec h)
  · simp only [sectionDescent,dif_neg h]

#print axioms sectionDescent_at_chosen
#print axioms sectionDescent_zero
end KnotHolonomy.ContractRevision20261109.SourceDependentSectionDescent

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261109.SourceNormalCoverDeckFiber
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
open SourceNormalDeckAlgebra

theorem rootOfUnity_eq_original_deckCircle (nu : ℕ) (hn : 0 < nu)
    (c : Circle) (hc : c ^ nu = 1) : ∃ k : ℤ, c = deckCircle nu k := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective c
  have hp : Circle.exp ((nu : ℝ) * t) = 1 := by
    rw [Circle.exp_natCast_mul, ht, hc]
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hp
  have hn' : (nu : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨k, ?_⟩
  rw [← ht, deckCircle]
  congr 1
  apply (eq_div_iff hn').2
  nlinarith [hk]

theorem tangentialProjection_normalUniformizingCoordinates (nu : ℕ) (z : Model 4) :
    tangentialProjection (normalUniformizingCoordinates nu z) = tangentialProjection z := by
  simp only [normalUniformizingCoordinates, map_add, tangentialProjection_idem,
    tangentialProjection_normalInclusion, add_zero]

/-- Literal four-dimensional fiber equality, retaining both original
tangential coordinates and the true normal radius. -/
theorem actualNormalUniformizingCoordinates_fiber (nu : ℕ) (hn : 0 < nu)
    (z w : Model 4) (hz : normalProjection z ≠ 0)
    (h : normalUniformizingCoordinates nu w = normalUniformizingCoordinates nu z) :
    ∃ k : ℤ, w = deckCoordinates nu k z := by
  have ht : tangentialProjection w = tangentialProjection z := by
    simpa only [tangentialProjection_normalUniformizingCoordinates] using
      congrArg tangentialProjection h
  have hnrm : coverMap nu (normalProjection w) = coverMap nu (normalProjection z) := by
    simpa only [normalProjection_normalUniformizingCoordinates] using
      congrArg normalProjection h
  obtain ⟨c, hc, hw⟩ := (coverMap_fiber_iff nu hz (normalProjection w)).mp hnrm
  obtain ⟨k, hk⟩ := rootOfUnity_eq_original_deckCircle nu hn c hc
  refine ⟨k, ?_⟩
  calc
    w = tangentialProjection w + normalInclusion (normalProjection w) :=
      (tangential_add_normal w).symm
    _ = tangentialProjection z + normalInclusion
        (normalRotation (deckCircle nu k) (normalProjection z)) := by rw [ht, hw, hk]
    _ = deckCoordinates nu k z := rfl

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
  (C : OrbifoldChart E nu omega)

/-- Equal physical base points in the genuine off-axis source differ by
the prescribed original deck transformation. -/
theorem actualCoverPoint_fiber (z w : OffAxisSource (G := G) nu C.chart)
    (h : coverPoint nu C.chart w = coverPoint nu C.chart z) :
    ∃ k : ℤ, w.val = deckCoordinates nu k z.val := by
  have hz : normalProjection z.val ≠ 0 := by
    intro hz
    exact z.property.2
      ((actualUniformizingMap_surface_iff G nu C.chart z.val z.property.1).mpr hz)
  apply actualNormalUniformizingCoordinates_fiber nu C.positive_order z.val w.val hz
  apply C.chart.chart.injOn w.property.1 z.property.1
  exact congrArg Subtype.val h

#print axioms rootOfUnity_eq_original_deckCircle
#print axioms actualNormalUniformizingCoordinates_fiber
#print axioms actualCoverPoint_fiber
end KnotHolonomy.ContractRevision20261109.SourceNormalCoverDeckFiber

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261109.SourceNormalTensorInverse
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverLeviCivita
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldBaseDifferential
open KnotHolonomy.ContractRevision20261020.NativeMetricPullbackTensorNorm
open KnotHolonomy.ContractRevision20261020.NativeReferenceCoverEnergy
open KnotHolonomy.ContractRevision20261020.NativeSmoothNormalCoverMetric

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
include hS

/-- Positivity of the ORIGINAL pulled-back metric supplies bijectivity
of the literal covering differential, without a new tangent map. -/
theorem actualCoverTangent_bijective (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    Bijective (coverTangent nu (S.atlas.charts s).chart z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  apply actualMetricPullback_bijective_of_positive S.metricData.metric
    (coverPoint nu (S.atlas.charts s).chart z)
    (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
  intro v hv
  let e := NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val
  have hv' : e.symm v ≠ 0 := by
    intro h
    apply hv
    apply e.symm.injective
    exact h.trans (map_zero e.symm).symm
  have hp := (actualAtlasCoverSmoothMetric S hS s).positive z.val (e.symm v) hv'
  rw [actualAtlasCover_mfderiv_metric S hS s
    (coverPoint nu (S.atlas.charts s).chart z) z] at hp
  dsimp only [e] at hp
  rw [coverBaseExtension_mfderiv_apply, coverBaseExtension_apply] at hp
  exact hp

def actualCoverTangentEquiv (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    Model 4 ≃L[ℝ] TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact (LinearEquiv.ofBijective (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
    (actualCoverTangent_bijective S hS s z)).toContinuousLinearEquiv

theorem actualCoverTangentEquiv_apply (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v : Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualCoverTangentEquiv S hS s z v = coverTangent nu (S.atlas.charts s).chart z v := rfl

def actualNormalTensorInverse (s : Completion.Surface d) (p : ℕ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    ContinuousMultilinearMap ℝ
      (fun _ : Fin p => TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart z))
      (Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart z)) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact ((S.atlas.charts s).fiberIsometry z).symm.toContinuousLinearMap.compContinuousMultilinearMap
    (F.compContinuousLinearMap (fun _ : Fin p =>
      (actualCoverTangentEquiv S hS s z).symm.toContinuousLinearMap))

/-- All tangent slots and the original fiber are recovered exactly. -/
theorem actualNormalTensorInverse_pull (s : Completion.Surface d) (p : ℕ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (v : Fin p → Model 4) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    (S.atlas.charts s).fiberIsometry z
      (actualNormalTensorInverse S hS s p z F
        (fun j => coverTangent nu (S.atlas.charts s).chart z (v j))) = F v := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  change (S.atlas.charts s).fiberIsometry z
    (((S.atlas.charts s).fiberIsometry z).symm
      (F (fun j => (actualCoverTangentEquiv S hS s z).symm
        (coverTangent nu (S.atlas.charts s).chart z (v j))))) = F v
  simp only [LinearIsometryEquiv.apply_symm_apply, ← actualCoverTangentEquiv_apply S hS,
    ContinuousLinearEquiv.symm_apply_apply]

theorem actualNormalTensorInverse_zero (s : Completion.Surface d) (p : ℕ)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualNormalTensorInverse S hS s p z 0 = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  ext v
  simp [actualNormalTensorInverse]

#print axioms actualCoverTangent_bijective
#print axioms actualNormalTensorInverse_pull
end KnotHolonomy.ContractRevision20261109.SourceNormalTensorInverse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261109.SourceNormalTensorDescent
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open SourceNormalCoverDeckFiber SourceNormalTensorInverse SourceNormalDeckAction

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualNormalTensorDescent (s : Completion.Surface d) (p : ℕ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    CovariantTensor S.bundle p := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact SourceDependentSectionDescent.sectionDescent
    (coverPoint nu (S.atlas.charts s).chart)
    (fun z => actualNormalTensorInverse S hS s p z (f z.val))

theorem actualNormalTensorDescent_at_chosen (s : Completion.Surface d) (p : ℕ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (q : ASDGeometry.Complement S.completion)
    (hq : ∃ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      coverPoint nu (S.atlas.charts s).chart z = q) :
    letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
    actualNormalTensorDescent S hS s p f
      (coverPoint nu (S.atlas.charts s).chart (Classical.choose hq)) =
      actualNormalTensorInverse S hS s p (Classical.choose hq) (f (Classical.choose hq).val) := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  exact SourceDependentSectionDescent.sectionDescent_at_chosen
    (V := fun q : ASDGeometry.Complement S.completion => ContinuousMultilinearMap ℝ
      (fun _ : Fin p => TangentSpace (𝓡 4) q) (Fiber S.bundle q))
    (coverPoint nu (S.atlas.charts s).chart)
    (fun z => actualNormalTensorInverse S hS s p z (f z.val)) q hq

/-- Every original sheet recovers the SAME full model tensor. -/
theorem actualNormalTensorDescent_pullback_offAxis (s : Completion.Surface d) (p : ℕ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hdeck : ∀ k : ℤ, deckPull S.bundle (S.atlas.charts s) k f = f)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) :
    nativeNormalTensorPullback S s (actualNormalTensorDescent S hS s p f) z.val = f z.val := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  classical
  let q := coverPoint nu (S.atlas.charts s).chart z
  have hq : ∃ w : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
      coverPoint nu (S.atlas.charts s).chart w = q := ⟨z,rfl⟩
  let w := Classical.choose hq
  let T := actualNormalTensorDescent S hS s p f
  let M := nativeNormalTensorPullback S s T
  have hw : M w.val = f w.val := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [nativeNormalTensorPullback_offAxis S s T w v]
    have ht : T (coverPoint nu (S.atlas.charts s).chart w) =
        actualNormalTensorInverse S hS s p w (f w.val) :=
      actualNormalTensorDescent_at_chosen S hS s p f q hq
    have hh := congrArg (fun Q : ContinuousMultilinearMap ℝ
        (fun _ : Fin p => TangentSpace (𝓡 4) (coverPoint nu (S.atlas.charts s).chart w))
        (Fiber S.bundle (coverPoint nu (S.atlas.charts s).chart w)) =>
      (S.atlas.charts s).fiberIsometry w
        (Q (fun j => coverTangent nu (S.atlas.charts s).chart w (v j)))) ht
    exact hh.trans (actualNormalTensorInverse_pull S hS s p w (f w.val) v)
  obtain ⟨k,hk⟩ := actualCoverPoint_fiber S.bundle (S.atlas.charts s) z w
    (Classical.choose_spec hq)
  have hM := congrFun (actualNormalTensorPullback_deck_fixed S s T k) z.val
  have hf := congrFun (hdeck k) z.val
  change deckTensorLinear S.bundle (S.atlas.charts s) p k
    (M (deckCoordinates nu k z.val)) = M z.val at hM
  rw [← hk, hw] at hM
  change deckTensorLinear S.bundle (S.atlas.charts s) p k
    (f (deckCoordinates nu k z.val)) = f z.val at hf
  rw [← hk] at hf
  exact hM.symm.trans hf

theorem actualNormalTensorDescent_pullback (s : Completion.Surface d) (p : ℕ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hdeck : ∀ k : ℤ, deckPull S.bundle (S.atlas.charts s) k f = f)
    (hzero : ∀ z, z ∉ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart → f z = 0) :
    nativeNormalTensorPullback S s (actualNormalTensorDescent S hS s p f) = f := by
  funext z
  by_cases hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  · exact actualNormalTensorDescent_pullback_offAxis S hS s p f hdeck ⟨z,hz⟩
  · simp only [nativeNormalTensorPullback,dif_neg hz,hzero z hz]

/-- The descended tensor vanishes outside the actual physical image of
the original model support. No unrelated physical representative is used. -/
theorem actualNormalTensorDescent_zero_outside_image (s : Completion.Surface d) (p : ℕ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (P : Set (Model 4)) (hzero : ∀ z, z ∉ P → f z = 0)
    (q : ASDGeometry.Complement S.completion)
    (hq : q.val ∉ ASDGeometry.uniformizingMap S.completion nu (S.atlas.charts s).chart '' P) :
    actualNormalTensorDescent S hS s p f q = 0 := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  unfold actualNormalTensorDescent
  apply SourceDependentSectionDescent.sectionDescent_zero
  intro z hz
  have hzP : z.val ∉ P := by
    intro hzP
    apply hq
    exact ⟨z.val,hzP,congrArg Subtype.val hz⟩
  rw [hzero z.val hzP,actualNormalTensorInverse_zero S hS]

#print axioms actualNormalTensorDescent_pullback
#print axioms actualNormalTensorDescent_zero_outside_image
end KnotHolonomy.ContractRevision20261109.SourceNormalTensorDescent
