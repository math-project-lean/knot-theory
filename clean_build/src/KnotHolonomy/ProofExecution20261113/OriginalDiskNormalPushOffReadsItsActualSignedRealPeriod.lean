import KnotHolonomy.ProofExecution20261113.OriginalDiskBoundaryReadsItsActualChosenNormalCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalDiskNormalPushOffRealizesItsActualSignedTubeSlope
import KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsPeripheralClass

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
open scoped _root_.Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 8192
open KnotHolonomy.Family
open KnotHolonomy.Handoff20261011
open KnotHolonomy.Handoff20261011.CanonicalCollarMeridian
open KnotHolonomy.Family.KnotExteriorPeripheralLoops
open KnotHolonomy.Family.DoubleTwistPresentationComparison
open KnotHolonomy.ProofExecution20261021
open KnotHolonomy.ProofExecution20261021.SourceCanonicalHolonomyReadback
open KnotHolonomy.ProofExecution20261021.SourceOriginalRepresentationComparison
open KnotHolonomy.ProofExecution20261021.SourceActualGeometryBindings
open KnotHolonomy.FullContracts20261013
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16600000
open KnotHolonomy.ProofExecution20261113.OriginalPhysicalSourceModelsCarryTheirActualDistinctReadbackFrames
open KnotHolonomy.FullContracts20261013.BoundaryModelRetained
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Handoff20261011.ActualTargetBirthInputs
open SourceOriginalCollarGaugeNormalization
set_option maxHeartbeats 22300000
set_option maxRecDepth 14900
open KnotHolonomy.ProofExecution20261113
open OriginalSourceNormalizationsPreserveBothPhysicalHolonomiesAndLongitudes
open OriginalPhysicalSourceFlatClassificationIncludesTheTrueGaugeEquation
open OriginalSmoothFlatHolonomyClassifiesGaugesWithAnyPrescribedBaseValue
set_option maxHeartbeats 24200000

open KnotHolonomy.ProofExecution20261113
open OriginalFiniteFlatDifferencesAreMeridionalAndTheIncomingLimitIsPureGauge
open OriginalGenericBoundaryReferenceExistsOnEveryKnot
open OriginalSourceFlatClassificationUsesTheTwoLiteralNormalForms
open KnotHolonomy.Dots.Interface KnotHolonomy.Unknotting.DiagramEquivalence
open MeasureTheory OriginalFullPerturbedBodyHasItsActualEnergyControl
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261020
open scoped ENNReal NNReal InnerProductSpace
local instance (K : Representative) : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K
set_option maxHeartbeats 26700000
set_option synthInstance.maxHeartbeats 1240000
open KnotHolonomy.ProofExecution20261113
open OriginalWeakFiniteGaugeShiftHasTheExactIntegralPeriodAtEveryCompatibleFrequency
open OriginalNormalizedSourceCubicIsExactlyTheActualIntegralAction
open KnotHolonomy.Dots.Development.HolonomyPerturbation
set_option maxHeartbeats 34700000
set_option maxRecDepth 19000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalThreeNativeWeakCurvaturesReadOneActualFiniteEndStrip
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
set_option maxHeartbeats 28400000

open Bundle
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open OriginalIncomingReferenceHasItsActualZeroRealPreferredPeriod

open KnotHolonomy.ProofExecution20261113.OriginalSameSelectedOutgoingReferenceHasItsExactRealRotationPeriod
open KnotHolonomy.ProofExecution20261113.OriginalSameTwoEndBoundaryRetainsItsExactRealOutputRotationPeriod
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsActualPhase
open KnotHolonomy.ProofExecution20261113.OriginalPoleGaussIntegralReadsPeripheralClass
open DoubleTwistCanonicalPeripheral DoubleTwistCutMeridians KnotFramingCorrection
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop positiveClass)
open scoped unitInterval

open KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriod
open KnotHolonomy.ProofExecution20261113.OriginalReferenceRealPreferredLongitudePeriodIndependent
open KnotHolonomy.Family.KnotNormalTwoFrame (normalDirectionsCLM)

open KnotHolonomy.ProofExecution20261113.OriginalDiskBoundaryReadsItsActualChosenNormalCoordinates
open KnotHolonomy.ProofExecution20261113.OriginalDiskNormalPushOffRealizesItsActualSignedTubeSlope
open KnotHolonomy.ProofExecution20261113.OriginalImmersedDiskHasItsActualPositiveRadialNormalFrame
open KnotHolonomy.Family.KnotLongitudeKernel (integerMap_corrected_longitude)
open KnotHolonomy.Family.KnotExteriorPeripheralLoops (complementMeridian)
open KnotHolonomy.Topology.CircleFundamentalGroup (positiveLoop positiveClass)
open KnotHolonomy.Unknotting.KnotType (S3)

namespace KnotHolonomy.ProofExecution20261113.OriginalDiskNormalPushOffReadsItsActualSignedRealPeriod

universe u

local notation "τ" => FundamentalGroup.fundamentalGroupMulEquivOfPath

private theorem actual_clock_surjective : Surjective sourcePeriodClock := by
  intro z
  obtain ⟨t,ht⟩ := Circle.exp_surjective z
  have hn : 2 * Real.pi ≠ 0 := ne_of_gt Real.two_pi_pos
  refine ⟨t/(2*Real.pi),?_⟩
  change Circle.exp (2*Real.pi*(t/(2*Real.pi))) = z
  rw [show 2*Real.pi*(t/(2*Real.pi)) = t by field_simp]
  exact ht

private theorem unchanged_read_under_equal_maps {X : Type*} [TopologicalSpace X]
    {U V : C(Circle,X)} (he : U = V) {b : X} (hU : U 1 = b) (hV : V 1 = b) :
    FundamentalGroup.mapOfEq U hU positiveClass = FundamentalGroup.mapOfEq V hV positiveClass := by
  subst V
  rfl

private theorem unchanged_read_under_endpoint_cast {X : Type*} [TopologicalSpace X]
    {a x y : X} (e : x = y) (w : Path a x) (g : FundamentalGroup X x) :
    (τ (w.cast rfl e.symm)).symm (g.toPath.cast e.symm e.symm) = (τ w).symm g := by
  cases e
  rw [Path.cast_rfl_rfl,Path.Homotopic.Quotient.cast_rfl_rfl]

private theorem common_polar_point_keeps_same_access {X : Type*} [TopologicalSpace X]
    {P J : C(Circle,X)} {b y : X} (hP : P 1 = y) (hJ : J 1 = y)
    (w : Path b (J 1))
    (h : FundamentalGroup.mapOfEq P hP positiveClass = FundamentalGroup.mapOfEq J hJ positiveClass) :
    let wP := w.cast rfl (hP.trans hJ.symm)
    (τ wP).symm (FundamentalGroup.map P 1 positiveClass) =
      (τ w).symm (FundamentalGroup.map J 1 positiveClass) := by
  intro wP
  have hw : wP.cast rfl hP.symm = w.cast rfl hJ.symm := by
    ext t
    rfl
  have eP := unchanged_read_under_endpoint_cast hP wP (FundamentalGroup.map P 1 positiveClass)
  have eJ := unchanged_read_under_endpoint_cast hJ w (FundamentalGroup.map J 1 positiveClass)
  rw [hw] at eP
  have hp' : (τ (w.cast rfl hJ.symm)).symm
      (FundamentalGroup.mapOfEq P hP positiveClass) =
      (τ wP).symm (FundamentalGroup.map P 1 positiveClass) := by
    rw [FundamentalGroup.mapOfEq_apply]
    exact eP
  have hj' : (τ (w.cast rfl hJ.symm)).symm
      (FundamentalGroup.mapOfEq J hJ positiveClass) =
      (τ w).symm (FundamentalGroup.map J 1 positiveClass) := by
    rw [FundamentalGroup.mapOfEq_apply]
    exact eJ
  exact hp'.symm.trans ((congrArg (τ (w.cast rfl hJ.symm)).symm h).trans hj')

private theorem polar_interior_avoids_outer_pole (K : Representative) (r : ℝ)
    (hr : 0 < r) (hsmall : r < tubeRadius K) (z q : Circle) :
    tubeMap K (z,r • circlePoint q) ≠
      (KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K) : S3) := by
  intro he
  have hz : (z,r • circlePoint q) ∈ closedRadialDomain (tubeRadius K) := by
    change ‖r • circlePoint q‖ ≤ tubeRadius K
    rw [norm_smul,Real.norm_of_nonneg hr.le,circlePoint_norm,mul_one]
    exact hsmall.le
  change tubeMap K (z,r • circlePoint q) = tubeMap K (boundarySource K (1,1)) at he
  have hh := tubeMap_injOn_closed K hz (boundarySource_mem_closed K (1,1)) he
  have hnorm := congrArg (fun x : KnotTubeMap.Source => ‖x.2‖) hh
  change ‖r • circlePoint q‖ = ‖radialCoordinates K 1‖ at hnorm
  rw [norm_smul,Real.norm_of_nonneg hr.le,circlePoint_norm,mul_one,radialCoordinates_norm] at hnorm
  exact hsmall.ne hnorm

/-- The signed winding of the actual global disk-frame direction determines the normalized
push-off's actual peripheral class. The ordered Gauss integral is read at exactly the old
exterior pole and with the same access path as the actual outgoing connection clock. The
remaining geometric Euler/double-point comparison is not replaced by a zero assertion. -/
theorem same_disk_push_off_reads_the_original_selected_period_at_its_signed_slope :
  ∀ (m : ℕ) (hm : 2 ≤ m) (x : ParameterInterval m), x ∈ spectralParameters m →
    ∀ (ν ell : ℕ), 0 < (ν : ℝ) → (ν : ℝ) * x.val = (ell : ℝ) →
    let K := OrientedDoubleTwistEmbedding.actualRepresentative m
    ∀ d : ImmersedDisk K,
    let F := Classical.choose (original_immersed_disk_has_its_actual_positive_radial_normal_frame d)
    let b : Complement K := KnotExterior.exteriorInclusion K (KnotExterior.boundaryPoint K)
    ∃ (Q : Circle → E2 →L[ℝ] E2) (p : C(Circle,Circle)) (j : ℤ) (θ : C(unitInterval,ℝ)),
      let v := Q 1 (circlePoint 1)
      ContMDiff (𝓡 1) 𝓘(ℝ,E2 →L[ℝ] E2) ∞ Q ∧
      (∀ z : Circle, Bijective (Q z) ∧
        ∀ u : E2, F (circlePoint z) (Q z u) = normalDirectionsCLM K z u) ∧
      v ≠ 0 ∧ p 1 = 1 ∧ θ 0 = 0 ∧ θ 1 = j • (2 * Real.pi) ∧
      (∀ t : unitInterval, Circle.exp (θ t) = p (positiveLoop t)) ∧
      (∀ z : Circle, circlePoint (p z) = ‖(Q z).inverse v‖⁻¹ • (Q z).inverse v) ∧
      ∃ B : ∀ e : Bool, FlatConnection (ASDGeometry.endKnot (K := K) e),
        let bd : ASDReference.BoundaryConnections (K := K) := fun e => (B e).val
        (B true).val.val = (referenceB m hm x.val).form ∧
        ASDReference.BoundaryNormalForm ν ell bd ∧
        (∀ (e : Bool) (y : Complement (ASDGeometry.endKnot (K := K) e))
          (u : TangentSpace (𝓡 3) y), ∃ c : ℝ, (bd e).val y u = c • BoundaryModel.generator) ∧
        (∀ a : ℝ, incomingPreferredRadius a < collarExtensionInnerRadius unknotRepresentative →
          incomingPreferredRealPeriod (bd false).val a = 0) ∧
        (∀ (disk : ImmersedDisk K) (S : ASDSetup.Raw.{u} disk ν x.val),
          S.boundary = bd → S.BoundaryIsFlat) ∧
        ∃ (k g ε : ℝ), k ≠ 0 ∧ g ≠ 0 ∧ 0 < ε ∧ ε ≤ tubeRadius K ∧ ε ≤ r0 m hm ∧
          ∀ r : ℝ, 0 < r → r < ε →
            ∃ (a : ℝ) (J : C(Circle, Complement K)) (w : Path b (J 1))
              (P : C(Circle,Complement K)) (wP : Path b (P 1)),
              outwardClockRadius K a = r ∧
              (∀ t : ℝ, outwardClock K j a t = J (sourcePeriodClock t)) ∧
              (∀ t : unitInterval, ((w t : S3) : KnotHolonomy.Dots.SharedGeometry.E4) =
                (Real.sqrt (1+‖(r+(1-(t : ℝ))*(tubeRadius K-r)) • circlePoint 1‖^2))⁻¹ •
                  (d.map (circlePoint 1) +
                    F (circlePoint 1) (Q 1 ((r+(1-(t : ℝ))*(tubeRadius K-r)) • circlePoint 1)))) ∧
              (∀ t : unitInterval, (wP t : S3) = (w t : S3)) ∧
              ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => (P z : S3)) ∧
              (∀ z : Circle, (P z : S3) = tubeMap K (z,r • circlePoint (p z))) ∧
              (∀ z : Circle, ((P z : S3) : KnotHolonomy.Dots.SharedGeometry.E4) = (Real.sqrt (1+r^2))⁻¹ •
                (d.map (circlePoint z) + F (circlePoint z) ((r / ‖(Q z).inverse v‖) • v))) ∧
              (FundamentalGroup.fundamentalGroupMulEquivOfPath wP).symm (FundamentalGroup.map P 1 positiveClass) = correctedComplementLongitude K (-j) ∧
              let G := orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3))
              G = orderedPoleGaussIntegral K (b : S3) (fun z => (J z : S3)) ∧
              G = g * ((correctionInteger m + j : ℤ) : ℝ) ∧
              outwardRealPeriod K j a (bd true).val = (-(x.val*(2*Real.pi))/k)*G ∧
              (outwardRealPeriod K j a (bd true).val = 0 ↔ -j = correctionInteger m) := by
  intro m hm x hx ν ell hν hcompat K d F b
  obtain ⟨Q,hQ,hFQ,B,hB,hN,hDiag,hIn,hFlat,k,δ,hk,hδ,hδr,hReads⟩ :=
    the_same_disk_frame_reads_the_actual_selected_real_longitude_and_access_path.{u}
      m hm x hx ν ell hν hcompat d
  obtain ⟨p,j,θ,hv,hp,hzero,hper,he,hphase,hpush⟩ :=
    actual_disk_frame_push_off_has_its_normalized_signed_slope d F Q hQ
      (fun z => (hFQ z).1) (fun z => (hFQ z).2.1)
  have hKb (z : Circle) : K z ≠ (b : S3) := fun hb =>
    b.property ⟨z,hb⟩
  obtain ⟨A,hg,hfactor,hread⟩ :=
    actual_positive_double_twist_gauss_integral_reads_its_integer_class m (b : S3) hKb
  let g := (A (complementMeridian K)).toAdd
  let ε := min δ (tubeRadius K)
  refine ⟨Q,p,j,θ,hQ,fun z => ⟨(hFQ z).1,(hFQ z).2.1⟩,
    hv,hp,hzero,hper,he,hphase,B,hB,hN,hDiag,hIn,hFlat,k,g,ε,hk,hg,
    lt_min hδ (tubeRadius_pos K),min_le_right _ _,(min_le_left _ _).trans hδr,?_⟩
  intro r hr hrε
  have hR : r < tubeRadius K := hrε.trans_le (min_le_right _ _)
  obtain ⟨a,ha,_,hall⟩ := hReads r hr (hrε.trans_le (min_le_left _ _))
  obtain ⟨J,w,hJ,hclock,hw,hJG,hJC,hJRatio,hJZero⟩ := hall (-j)
  obtain ⟨T,hT,hphys,hPsm,hPbase,hCbase,heq⟩ := hpush r hr hR.le
  let P : C(Circle,Complement K) := T.comp ⟨fun z => (z,p z), continuous_id.prodMk p.continuous⟩
  have hJtube (z : Circle) : (J z : S3) = tubeMap K (z,r • circlePoint (z ^ j)) := by
    obtain ⟨t,ht⟩ := actual_clock_surjective z
    rw [← ht]
    apply Subtype.ext
    have hG := hJG t
    simp only [neg_neg] at hG
    exact hG.trans ((hFQ (sourcePeriodClock t)).2.2.2 r ((sourcePeriodClock t)^j))
  have hJident : T.comp (correctedSlopeMap (-j)) = J := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change (T (z,z ^ (-(-j))) : S3) = (J z : S3)
    rw [neg_neg,hT,hJtube]
  have hJbase : J 1 = T (1,1) := (congrArg (fun L : C(Circle,Complement K) => L 1) hJident).symm.trans hCbase
  let wP : Path b (P 1) := w.cast rfl (hPbase.trans hJbase.symm)
  have hclasses : FundamentalGroup.mapOfEq P hPbase positiveClass =
      FundamentalGroup.mapOfEq J hJbase positiveClass :=
    heq.trans (unchanged_read_under_equal_maps hJident hCbase hJbase)
  have hTransport := common_polar_point_keeps_same_access hPbase hJbase w hclasses
  have hClass := hTransport.trans hJC
  have hPpole (z : Circle) : (P z : S3) ≠ (b : S3) := by
    change (T (z,p z) : S3) ≠ (b : S3)
    rw [hT]
    exact polar_interior_avoids_outer_pole K r hr hR z (p z)
  have hJpole (z : Circle) : (J z : S3) ≠ (b : S3) := by
    rw [hJtube]
    exact polar_interior_avoids_outer_pole K r hr hR z (z^j)
  let G := orderedPoleGaussIntegral K (b : S3) (fun z => (P z : S3))
  have hGChar :=
    hread P hPsm hPpole wP
  have hGJ :=
    hread J hJ hJpole w
  have hGeq : G = orderedPoleGaussIntegral K (b : S3) (fun z => (J z : S3)) :=
    hGChar.trans ((congrArg (fun c => (A c).toAdd) hTransport).trans hGJ.symm)
  have hGI : (actualIntegerMap m (correctedComplementLongitude K (-j))).toAdd =
      correctionInteger m + j := by
    have hin := congrArg Multiplicative.toAdd
      (integerMap_corrected_longitude K (actualIntegerMap m) (actualIntegerMap_meridian m) (-j))
    change _ = -(-j) + correctionInteger m at hin
    simpa only [neg_neg,add_comm j] using hin
  have hGVal : G = g * ((correctionInteger m + j : ℤ) : ℝ) :=
    hGChar.trans ((congrArg (fun c => (A c).toAdd) hClass).trans
      ((hfactor (correctedComplementLongitude K (-j))).trans
        (congrArg (fun q : ℤ => g * (q : ℝ)) hGI)))
  refine ⟨a,J,w,P,wP,ha,by simpa only [neg_neg] using hclock,hw,fun _ => rfl,hPsm,
    fun z => hT z (p z),hphys,hClass,hGeq,hGVal,?_,?_⟩
  · change outwardRealPeriod K j a (B true).val.val =
        (-(x.val*(2*Real.pi))/k)*G
    calc
      _ = (-(x.val*(2*Real.pi))/k) *
          orderedPoleGaussIntegral K (b : S3) (fun z => (J z : S3)) := by
        simpa only [neg_neg] using hJRatio
      _ = _ := congrArg (fun q : ℝ => (-(x.val*(2*Real.pi))/k)*q) hGeq.symm
  · simpa only [neg_neg] using hJZero

end KnotHolonomy.ProofExecution20261113.OriginalDiskNormalPushOffReadsItsActualSignedRealPeriod
