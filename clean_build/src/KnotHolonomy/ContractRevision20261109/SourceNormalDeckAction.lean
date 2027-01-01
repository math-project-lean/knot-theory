import KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck
import KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness
import KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor

/-! Algebra and isometry of the literal original normal deck map.
These are geometric suppliers for finite averaging on the full cover;
they impose no regularity or completion premise on a target. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
namespace KnotHolonomy.ContractRevision20261109.SourceNormalDeckAlgebra
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldDeckDifferential
open KnotHolonomy.ContractRevision20261020.NativeAxisCurvatureUniqueness

theorem tangentialProjection_idem (z : Model 4) :
    tangentialProjection (tangentialProjection z) = tangentialProjection z := by
  ext i
  fin_cases i <;> simp [tangentialProjection,EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply]

theorem tangentialProjection_normalInclusion (z : Model 2) :
    tangentialProjection (normalInclusion z) = 0 := by
  ext i
  fin_cases i <;> simp [tangentialProjection,normalInclusion,EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply]

theorem normalProjection_tangentialProjection (z : Model 4) :
    normalProjection (tangentialProjection z) = 0 := by
  ext i
  fin_cases i <;> simp [normalProjection,tangentialProjection,EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply]

theorem normalProjection_normalInclusion (z : Model 2) :
    normalProjection (normalInclusion z) = z := by
  ext i
  fin_cases i <;> simp [normalProjection,normalInclusion,EuclideanSpace.inner_single_left,
    EuclideanSpace.basisFun_apply]

theorem tangential_add_normal (z : Model 4) :
    tangentialProjection z + normalInclusion (normalProjection z) = z := by
  ext i
  fin_cases i <;> simp [normalProjection,normalInclusion,tangentialProjection,
    EuclideanSpace.inner_single_left,EuclideanSpace.basisFun_apply]

theorem deckCircle_zero (nu : ℕ) : deckCircle nu 0 = 1 := by
  simp [deckCircle]

theorem deckCircle_add (nu : ℕ) (k l : ℤ) :
    deckCircle nu (k+l) = deckCircle nu k * deckCircle nu l := by
  rw [deckCircle,deckCircle,deckCircle,← Circle.exp_add]
  congr 1
  push_cast
  ring

theorem deckCircle_order (nu : ℕ) (hn : 0 < nu) : deckCircle nu (nu : ℤ) = 1 := by
  have hn' : (nu : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [deckCircle]
  push_cast
  rw [mul_div_cancel_right₀ _ hn']
  simpa only [zero_add,Circle.exp_zero] using Circle.exp_add_two_pi (0 : ℝ)

theorem actualDeckCoordinates_zero (nu : ℕ) (z : Model 4) : deckCoordinates nu 0 z=z := by
  rw [deckCoordinates,deckCircle_zero,normalRotation_one,tangential_add_normal]

theorem actualDeckCoordinates_add (nu : ℕ) (k l : ℤ) (z : Model 4) :
    deckCoordinates nu (k+l) z = deckCoordinates nu k (deckCoordinates nu l z) := by
  simp only [deckCoordinates,map_add,tangentialProjection_idem,
    tangentialProjection_normalInclusion,normalProjection_tangentialProjection,
    normalProjection_normalInclusion,add_zero,zero_add,deckCircle_add,normalRotation_mul]

theorem actualDeckCoordinates_order (nu : ℕ) (hn : 0 < nu) (z : Model 4) :
    deckCoordinates nu (nu : ℤ) z = z := by
  rw [deckCoordinates,deckCircle_order nu hn,normalRotation_one,tangential_add_normal]

theorem actualDeckCoordinates_neg_cancel (nu : ℕ) (k : ℤ) (z : Model 4) :
    deckCoordinates nu (-k) (deckCoordinates nu k z)=z := by
  rw [← actualDeckCoordinates_add,neg_add_cancel,actualDeckCoordinates_zero]

theorem actualDeckCoordinates_coordinates (nu : ℕ) (k : ℤ) (z : Model 4) :
    deckCoordinates nu k z = WithLp.toLp 2
      ![z 0,z 1,normalRotation (deckCircle nu k) (normalProjection z) 0,
        normalRotation (deckCircle nu k) (normalProjection z) 1] := by
  ext i
  fin_cases i <;> simp [deckCoordinates,tangentialProjection,normalInclusion,
    EuclideanSpace.inner_single_left,EuclideanSpace.basisFun_apply]

theorem actualDeckCoordinates_norm (nu : ℕ) (k : ℤ) (z : Model 4) :
    ‖deckCoordinates nu k z‖=‖z‖ := by
  have h := congrArg (fun a : ℝ => a^2) (normalRotation_norm (deckCircle nu k) (normalProjection z))
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq] at h
  simp [Fin.sum_univ_succ,normalProjection_coordinates] at h
  have hs : ‖deckCoordinates nu k z‖^2=‖z‖^2 := by
    rw [actualDeckCoordinates_coordinates]
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ,normalProjection_coordinates]
    nlinarith
  nlinarith [norm_nonneg (deckCoordinates nu k z),norm_nonneg z]

/-- The isometry has the literal original deckCoordinates as its value. -/
def actualDeckIsometry (nu : ℕ) (k : ℤ) : Model 4 ≃ₗᵢ[ℝ] Model 4 :=
  { toLinearEquiv :=
      { toLinearMap := (actualDeckLinear nu k).toLinearMap
        invFun := deckCoordinates nu (-k)
        left_inv := actualDeckCoordinates_neg_cancel nu k
        right_inv := fun z => by
          change deckCoordinates nu k (deckCoordinates nu (-k) z)=z
          rw [← actualDeckCoordinates_add,add_neg_cancel,actualDeckCoordinates_zero] }
    norm_map' := actualDeckCoordinates_norm nu k }

theorem actualDeckIsometry_apply (nu : ℕ) (k : ℤ) (z : Model 4) :
    actualDeckIsometry nu k z=deckCoordinates nu k z := rfl

#print axioms actualDeckIsometry
end KnotHolonomy.ContractRevision20261109.SourceNormalDeckAlgebra

/-! The original finite deck action on every covariant tensor slot.
The same canonical physical pullback is fixed pointwise, including its
specified zero values on the axis and outside the chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261109.SourceNormalDeckAction
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldDeckDifferential
open KnotHolonomy.ContractRevision20261020.NativeOrbifoldTensorDeck
open KnotHolonomy.ContractRevision20261020.NativeCanonicalNormalTensor
open SourceNormalDeckAlgebra
local instance (p : ℕ) : NormedAddCommGroup
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedAddCommGroup
local instance (p : ℕ) : NormedSpace ℝ
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :=
  ContinuousMultilinearMap.normedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ}
  (C : OrbifoldChart E nu omega)

theorem isotropy_neg_cancel (k : ℤ) (v : AdjointModel) :
    C.isotropy (-k) (C.isotropy k v)=v := by
  rw [← C.isotropy_add,neg_add_cancel,C.isotropy_zero]
  rfl

theorem isotropy_neg_order (v : AdjointModel) : C.isotropy (-(nu : ℤ)) v=v := by
  have h := isotropy_neg_cancel E C (nu : ℤ) v
  rwa [C.isotropy_order] at h

def deckTensorLinear (p : ℕ) (k : ℤ) :
    (ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel :=
  ((ContinuousLinearMap.compContinuousMultilinearMapL
    ℝ (fun _ : Fin p => Model 4) AdjointModel AdjointModel)
      (C.isotropy (-k)).toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
      ℝ (fun _ : Fin p => Model 4) (fun _ : Fin p => Model 4) AdjointModel)
        (fun _ => actualDeckLinear nu k))

theorem deckTensorLinear_apply {p : ℕ} (k : ℤ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (v : Fin p → Model 4) :
    deckTensorLinear E C p k T v = C.isotropy (-k)
      (T (fun i => deckCoordinates nu k (v i))) := rfl

theorem deckTensorLinear_zero {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    deckTensorLinear E C p 0 T=T := by
  ext v
  simp only [deckTensorLinear_apply,neg_zero,C.isotropy_zero,actualDeckCoordinates_zero]
  rfl

theorem deckTensorLinear_add {p : ℕ} (k l : ℤ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    deckTensorLinear E C p k (deckTensorLinear E C p l T)=deckTensorLinear E C p (k+l) T := by
  ext v
  simp only [deckTensorLinear_apply,← C.isotropy_add]
  have hi : -k + -l=-(k+l) := by ring
  rw [hi]
  congr 2
  apply congrArg (fun w => T w)
  funext i
  rw [← actualDeckCoordinates_add,add_comm l k]

theorem deckTensorLinear_order {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    deckTensorLinear E C p (nu : ℤ) T=T := by
  ext v
  simp only [deckTensorLinear_apply,actualDeckCoordinates_order nu C.positive_order,
    isotropy_neg_order E C]

def deckPull {p : ℕ} (k : ℤ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel :=
  fun z => deckTensorLinear E C p k (f (deckCoordinates nu k z))

theorem deckPull_zero {p : ℕ}
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    deckPull E C 0 f=f := by
  funext z
  simp only [deckPull,actualDeckCoordinates_zero,deckTensorLinear_zero]

theorem deckPull_add {p : ℕ} (k l : ℤ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    deckPull E C k (deckPull E C l f)=deckPull E C (k+l) f := by
  funext z
  simp only [deckPull,deckTensorLinear_add,← actualDeckCoordinates_add,add_comm l k]

theorem deckPull_order {p : ℕ}
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel) :
    deckPull E C (nu : ℤ) f=f := by
  funext z
  simp only [deckPull,actualDeckCoordinates_order nu C.positive_order,deckTensorLinear_order]

theorem deckPull_smooth {p : ℕ} (k : ℤ)
    (f : Model 4 → ContinuousMultilinearMap ℝ (fun _ : Fin p => Model 4) AdjointModel)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deckPull E C k f) :=
  (deckTensorLinear E C p k).contDiff.comp (hf.comp (actualDeckCoordinates_contDiff nu k))

theorem deck_offAxis_iff (k : ℤ) (z : Model 4) :
    deckCoordinates nu k z ∈ OffAxisSource (G := G) nu C.chart ↔
      z ∈ OffAxisSource (G := G) nu C.chart := by
  constructor
  · intro hz
    have h := (actualDeckOffAxis E C (-k) ⟨_,hz⟩).property
    simpa only [actualDeckOffAxis,actualDeckCoordinates_neg_cancel] using h
  · intro hz
    exact (actualDeckOffAxis E C k ⟨z,hz⟩).property

variable {nu : ℕ} {omega : ℝ} (S : ASDSetup.Raw.{u} d nu omega)

theorem actualNormalTensorPullback_deck_fixed (s : Completion.Surface d) {p : ℕ}
    (T : CovariantTensor S.bundle p) (k : ℤ) :
    deckPull S.bundle (S.atlas.charts s) k (nativeNormalTensorPullback S s T)=
      nativeNormalTensorPullback S s T := by
  funext z
  apply ContinuousMultilinearMap.ext
  intro v
  change (S.atlas.charts s).isotropy (-k)
    (nativeNormalTensorPullback S s T (deckCoordinates nu k z)
      (fun i => deckCoordinates nu k (v i)))=nativeNormalTensorPullback S s T z v
  by_cases hz : z ∈ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart
  · have h := actualTensorLift_deck_offAxis S.bundle (S.atlas.charts s)
      (coverPoint nu (S.atlas.charts s).chart ⟨z,hz⟩) T
      (nativeNormalTensorPullback S s T) (nativeNormalTensorPullback_offAxis S s T) k ⟨z,hz⟩ v
    simp only [actualDeckCoordinates_fderiv,actualDeckLinear_apply] at h
    rw [h,isotropy_neg_cancel]
  · have hk : deckCoordinates nu k z ∉ OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart :=
      fun h => hz ((deck_offAxis_iff S.bundle (S.atlas.charts s) k z).mp h)
    simp only [nativeNormalTensorPullback,dif_neg hz,dif_neg hk,
      ContinuousMultilinearMap.zero_apply,map_zero]

#print axioms actualNormalTensorPullback_deck_fixed
end KnotHolonomy.ContractRevision20261109.SourceNormalDeckAction
