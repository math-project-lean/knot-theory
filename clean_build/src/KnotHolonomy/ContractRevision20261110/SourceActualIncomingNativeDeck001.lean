import KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeBoundaryLift001
import KnotHolonomy.ContractRevision20261110.SourceActualIncomingBoundaryDeck001

/-!
The literal positive fixed-ball deck rotation, restricted to the SAME
incoming unknot complement, maps under the actual whole boundary lift to
the inverse of the SAME frozen positive meridian in the subgroup quotient.
The endpoint is computed with the explicit path exp(2*pi*i*t/n), then
covering uniqueness extends that equality to every boundary point.
No local phase convention, frame equality along longitude, or monodromy
supplier is assumed.
DRAFT_UNCOMPILED: same-source build and exact-owner audit pending.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Set Function Filter Topology
open scoped Topology unitInterval

namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeDeck001
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotNormalFrame KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.ContractRevision20261031
open NativeActualMeridianFrozenTransport ActualKnotComplementPaths
open ActualBoundaryEndpointHomotopyGrid
open KnotHolonomy.ContractRevision20261109 SourceSubgroupCoverMonodromy
open SourceActualIncomingBallNative001 SourceActualIncomingBoundaryNative001
open SourceActualIncomingBoundaryGauge001 SourceActualIncomingBoundaryDeck001
open SourceActualIncomingNativeBoundaryLift001 SourceActualTwoCapUniversalGauge
open TauCeti TauCeti.UniversalCover

theorem actualIncomingNormalRotation_norm (c : Circle) (v : V4) :
    ‖incomingNormalRotation c v‖ = ‖v‖ := by
  have hs : ‖incomingNormalRotation c v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [incomingNormalRotation,incomingPlane_normal_norm_sq,norm_mul,Circle.norm_coe,one_mul,
      ←incomingPlane_normal_norm_sq,incomingPlane_normal_split]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs

theorem actualIncomingNormalRotation_continuous (c : Circle) : Continuous (incomingNormalRotation c) :=
  incomingPlaneProjection.continuous.add
    (incomingNormalEmbedding.continuous.comp
      (continuous_const.mul incomingNormalCoordinate.continuous))

theorem actualIncomingNormalRotation_smul (c : Circle) (a : ℝ) (v : V4) :
    incomingNormalRotation c (a • v) = a • incomingNormalRotation c v := by
  rw [incomingNormalRotation,map_smul,map_smul,mul_smul_comm,map_smul,←smul_add]
  rfl

theorem actualIncomingNormalRotation_normal_ne_zero (c : Circle) (v : V4)
    (hv : incomingNormalCoordinate v ≠ 0) : incomingNormalCoordinate (incomingNormalRotation c v) ≠ 0 := by
  rw [incomingNormalRotation_normal]
  have hc : (c : ℂ) ≠ 0 := norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num)
  exact mul_ne_zero hc hv

def actualIncomingBoundaryRotation (c : Circle) :
    C(Complement unknotRepresentative,Complement unknotRepresentative) where
  toFun q := ⟨⟨incomingNormalRotation c (q.val : V4),by
    rw [mem_sphere_zero_iff_norm,actualIncomingNormalRotation_norm]
    exact mem_sphere_zero_iff_norm.mp q.val.property⟩,by
      intro h
      have hzero := (SourceUnknotNormalCoordinates.sphere_unknot_image_iff
        (⟨incomingNormalRotation c (q.val : V4),by
          rw [mem_sphere_zero_iff_norm,actualIncomingNormalRotation_norm]
          exact mem_sphere_zero_iff_norm.mp q.val.property⟩ : UnitS3)).mp h
      exact actualIncomingNormalRotation_normal_ne_zero c (q.val : V4)
        (incomingBoundary_normal_ne_zero q)
        ((incomingNormalCoordinate_zero_iff _).mpr hzero)⟩
  continuous_toFun := (((actualIncomingNormalRotation_continuous c).comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

theorem actualIncomingBoundaryRotation_value (c : Circle) (q : Complement unknotRepresentative) :
    ((actualIncomingBoundaryRotation c q).val : V4) = incomingNormalRotation c (q.val : V4) := rfl

theorem actualIncomingBoundaryRotation_cover (n : ℕ) (hn : 0<n) (k : ℤ)
    (q : Complement unknotRepresentative) :
    incomingNativeBoundaryMap n (actualIncomingBoundaryRotation (deckCircle n k) q) =
      incomingNativeBoundaryMap n q := by
  apply Subtype.ext
  apply Subtype.ext
  exact incomingNativeCover_original_deck n hn k (q.val : V4)

theorem actualIncomingNormalRotation_position_normal (c : Circle) (w : ℂ) :
    incomingNormalRotation c (ambientPosition unknotRepresentative 1 + incomingNormalEmbedding w) =
      ambientPosition unknotRepresentative 1 + incomingNormalEmbedding ((c : ℂ)*w) := by
  rw [incomingNormalRotation,map_add,incomingPlaneProjection_position_one,
    incomingPlaneProjection_embedding,add_zero,map_add,incomingNormalCoordinate_position_one,
    incomingNormalCoordinate_embedding,zero_add]

theorem actualIncomingNormalRotation_meridian_formula (c : Circle) (r : ℝ) (z : Circle) :
    incomingNormalRotation c (ambientTube unknotRepresentative (1,r • circleCoordinates z)) =
      ambientTube unknotRepresentative (1,r • circleCoordinates (c*z)) := by
  have hs : scale (r • circleCoordinates z) = scale (r • circleCoordinates (c*z)) := by
    simp only [scale,denominator,norm_smul,circleCoordinates_norm,mul_one]
  rw [ambientTube,actualIncomingNormalRotation_smul,←incomingNormalEmbedding_circle,
    actualIncomingNormalRotation_position_normal,mul_smul_comm,
    ambientTube,←incomingNormalEmbedding_circle,Circle.coe_mul,hs]

theorem actualIncomingBoundaryRotation_frozen (c z : Circle) :
    actualIncomingBoundaryRotation c (nativeFrozenMeridianCircle unknotRepresentative z) =
      nativeFrozenMeridianCircle unknotRepresentative (c*z) := by
  apply Subtype.ext
  apply Subtype.ext
  exact actualIncomingNormalRotation_meridian_formula c (tubeRadius unknotRepresentative) z

def actualIncomingPositiveRootPath (n : ℕ) :
    Path incomingBoundaryBase
      (actualIncomingBoundaryRotation (deckCircle n 1) incomingBoundaryBase) where
  toFun t := nativeFrozenMeridianCircle unknotRepresentative
    (Circle.exp (2*Real.pi*(t : ℝ)/(n : ℝ)))
  continuous_toFun := (nativeFrozenMeridianCircle unknotRepresentative).continuous.comp
    (Circle.exp.continuous.comp ((continuous_const.mul continuous_subtype_val).div_const _))
  source' := by
    change nativeFrozenMeridianCircle unknotRepresentative (Circle.exp (2*Real.pi*0/(n : ℝ))) =
      nativeFrozenMeridianCircle unknotRepresentative 1
    simp
  target' := by
    change nativeFrozenMeridianCircle unknotRepresentative (Circle.exp (2*Real.pi*1/(n : ℝ))) =
      actualIncomingBoundaryRotation (deckCircle n 1) (nativeFrozenMeridianCircle unknotRepresentative 1)
    rw [actualIncomingBoundaryRotation_frozen]
    simp [deckCircle]

theorem actualIncomingPositiveRootPath_projection (n : ℕ) (hn : 0<n) (t : unitInterval) :
    incomingNativeBoundaryMap n (actualIncomingPositiveRootPath n t) =
      complementMeridianLoop unknotRepresentative t := by
  change incomingNativeBoundaryMap n (nativeFrozenMeridianCircle unknotRepresentative
    (Circle.exp (2*Real.pi*(t : ℝ)/(n : ℝ)))) =
      nativeFrozenMeridianCircle unknotRepresentative (Circle.exp (2*Real.pi*(t : ℝ)))
  rw [incomingNativeBoundaryMap_frozen_meridian,←Circle.exp_natCast_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  congr 2
  field_simp [hn0]

theorem actualIncomingPositiveMeridian_monodromy (n : ℕ) :
    ((actualIncomingBoundaryProjection_isCovering n).monodromy
      (complementMeridian unknotRepresentative).toPath (actualIncomingBoundaryBaseFiber n)).val =
      actualIncomingInverseMeridianDeckClass n • actualIncomingBoundaryBasepoint n := by
  letI := actualBoundary_stronglyLocallyContractible unknotRepresentative 1
  have h := subgroupProjection_monodromy_basepoint incomingBoundaryBase (incomingMeridianSubgroup n)
    (complementMeridian unknotRepresentative)
  rw [basepointLift_coe] at h
  exact h

theorem actualIncomingNativeBoundaryLift_positiveDeck_basepoint (n : ℕ) (hn : 0<n) :
    actualIncomingNativeBoundaryLift n
      (actualIncomingBoundaryRotation (deckCircle n 1) incomingBoundaryBase) =
        actualIncomingInverseMeridianDeckClass n • actualIncomingBoundaryBasepoint n := by
  let hp := actualIncomingBoundaryProjection_isCovering n
  let z := actualIncomingBoundaryRotation (deckCircle n 1) incomingBoundaryBase
  have hz : actualIncomingBoundaryProjection n (actualIncomingNativeBoundaryLift n z)=incomingBoundaryBase := by
    rw [actualIncomingNativeBoundaryLift_projection,actualIncomingBoundaryRotation_cover n hn 1]
    exact incomingNativeBoundaryMap_frozen_base n
  let e : (actualIncomingBoundaryProjection n) ⁻¹' {incomingBoundaryBase} :=
    ⟨actualIncomingNativeBoundaryLift n z,hz⟩
  let Gamma : Path (actualIncomingBoundaryBasepoint n) (actualIncomingNativeBoundaryLift n z) :=
    ((actualIncomingPositiveRootPath n).map (actualIncomingNativeBoundaryLift n).continuous).cast
      (actualIncomingNativeBoundaryLift_basepoint n).symm rfl
  have hMono : hp.monodromy (complementMeridian unknotRepresentative).toPath
      (actualIncomingBoundaryBaseFiber n) = e := by
    apply hp.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Gamma)
    change Path.Homotopic.Quotient.mk (Gamma.map hp.continuous) =
      Path.Homotopic.Quotient.mk ((complementMeridianLoop unknotRepresentative).cast _ _)
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    exact (actualIncomingNativeBoundaryLift_projection n (actualIncomingPositiveRootPath n t)).trans
      (actualIncomingPositiveRootPath_projection n hn t)
  exact (congrArg Subtype.val hMono).symm.trans (actualIncomingPositiveMeridian_monodromy n)

/-- Equality on the entire actual unknot complement, by covering
uniqueness after computing the genuine positive-path endpoint. -/
theorem actualIncomingNativeBoundaryLift_positiveDeck (n : ℕ) (hn : 0<n)
    (q : Complement unknotRepresentative) :
    actualIncomingNativeBoundaryLift n (actualIncomingBoundaryRotation (deckCircle n 1) q) =
      actualIncomingInverseMeridianDeckClass n • actualIncomingNativeBoundaryLift n q := by
  letI := actualComplement_pathConnected unknotRepresentative
  let F := (actualIncomingNativeBoundaryLift n).comp (actualIncomingBoundaryRotation (deckCircle n 1))
  let G : C(Complement unknotRepresentative,ActualIncomingBoundaryCover n) :=
    ⟨fun q => actualIncomingInverseMeridianDeckClass n • actualIncomingNativeBoundaryLift n q,
      (actualIncomingDeck_continuous n (actualIncomingInverseMeridianDeckClass n)).comp
        (actualIncomingNativeBoundaryLift n).continuous⟩
  have hproj : actualIncomingBoundaryProjection n ∘ F = actualIncomingBoundaryProjection n ∘ G := by
    funext a
    change actualIncomingBoundaryProjection n
      (actualIncomingNativeBoundaryLift n (actualIncomingBoundaryRotation (deckCircle n 1) a)) =
        actualIncomingBoundaryProjection n
          (actualIncomingInverseMeridianDeckClass n • actualIncomingNativeBoundaryLift n a)
    rw [actualIncomingDeck_projection,actualIncomingNativeBoundaryLift_projection,
      actualIncomingNativeBoundaryLift_projection,actualIncomingBoundaryRotation_cover n hn 1]
  have hbase : F incomingBoundaryBase=G incomingBoundaryBase := by
    change actualIncomingNativeBoundaryLift n
      (actualIncomingBoundaryRotation (deckCircle n 1) incomingBoundaryBase) =
        actualIncomingInverseMeridianDeckClass n • actualIncomingNativeBoundaryLift n incomingBoundaryBase
    rw [actualIncomingNativeBoundaryLift_basepoint]
    exact actualIncomingNativeBoundaryLift_positiveDeck_basepoint n hn
  exact congrFun ((actualIncomingBoundaryProjection_isCovering n).eq_of_comp_eq
    F.continuous G.continuous hproj incomingBoundaryBase hbase) q

#print axioms actualIncomingPositiveRootPath_projection
#print axioms actualIncomingNativeBoundaryLift_positiveDeck_basepoint
#print axioms actualIncomingNativeBoundaryLift_positiveDeck
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingNativeDeck001
