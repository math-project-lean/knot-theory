import KnotHolonomy.ProofExecution20261113.OriginalBothActualEndChartsRescaleTheMeasureAndVelocity
import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryPointProvidesTheActualEndChart
import KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAxisUsesOneDeckOrbitAndOneFilledMap
import KnotHolonomy.ProofExecution20261113.OriginalOneSmallAxisSheetHasBothVelocityAndMassBounds
import KnotHolonomy.ProofExecution20261113.OriginalTheSameFilledMapAtEveryAxisCenterProvidesTheEndChart
import KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
import KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
import KnotHolonomy.ProofExecution20261113.OriginalAxisCoverOffAxisHasItsActualSmoothLocalSheet
import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthParamDerivative
import KnotHolonomy.Dots.Development.SingularAnalysis.NativeRegularCollarResidual
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverReference
import KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCoverDeckGauge
import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalExponentialCalculus
import KnotHolonomy.Dots.Development.GaugeGeometry.PointwiseCalculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Function Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.ProofExecution20261113.OriginalFullPerturbedBodyHasItsActualEnergyControl
open MeasureTheory
open scoped ENNReal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open Topology Metric
open scoped InnerProductSpace NNReal
open ReferenceConnection
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.FullContracts20261013
open OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
open OriginalAxisBallDeckInvariantValuesDescendToTheirActualTube
open KnotHolonomy.Family
open CompatibleCover NormalCone
open private Sp vel_dilation from
  KnotHolonomy.ProofExecution20261113.OriginalBothActualEndChartsRescaleTheMeasureAndVelocity
open private AtEnd from
  KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryPointProvidesTheActualEndChart
open private W₀ Ω D₀ coverPoint axisBaseMap W₀_open D₀_open W₀_connected
  axis_radius deck_mult deck_normal shrink_axis shrink_good from
  KnotHolonomy.ProofExecution20261113.OriginalTheCenteredAxisUsesOneDeckOrbitAndOneFilledMap
open private axis_projects axis_jet from
  KnotHolonomy.ProofExecution20261113.OriginalOneSmallAxisSheetHasBothVelocityAndMassBounds
open private W_cut from
  KnotHolonomy.ProofExecution20261113.OriginalTheSameFilledMapAtEveryAxisCenterProvidesTheEndChart
open private N from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
open private axisDeck deck_source_coordinates axisCover axis_cover_deck from
  KnotHolonomy.ProofExecution20261113.OriginalWeakAxisValuesKeepTheirActualDeckCovariance
open private spatial_region_source from
  KnotHolonomy.ProofExecution20261113.OriginalAxisBallDeckInvariantValuesDescendToTheirActualTube
open private spatial_region_data actual_cover_differential from
  KnotHolonomy.ProofExecution20261113.OriginalEndAxisCoverHasItsActualFlatArclengthGeometry
open private complement_pull_derivative from
  KnotHolonomy.ProofExecution20261113.OriginalAxisCoverOffAxisHasItsActualSmoothLocalSheet
open private Read from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private readA from
  KnotHolonomy.ProofExecution20261113.OriginalTheLiftedTagsControlActualFlatRows
open private Forward Backward vel from
  KnotHolonomy.ProofExecution20261113.OriginalTheSamePulledGaugeControlsAllPhysicalCosts
open private Frame Frame.mk Frame.D Frame.π from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedFrameTransportsEveryWindow
open private Large Large.mk Large.F Large.W from
  KnotHolonomy.ProofExecution20261113.OriginalOnePuncturedChartProvidesItsMeasuredResidual
open OriginalTheCenteredAxisUsesOneDeckOrbitAndOneFilledMap
open OriginalOneSmallAxisSheetHasBothVelocityAndMassBounds
open OriginalTheSameFilledMapAtEveryAxisCenterProvidesTheEndChart OriginalEveryOrdinaryPointProvidesTheActualEndChart

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisGaugeCompletesBothEnds

variable {K : Representative} {n ℓ : ℕ} {c : Circle} {R s ω₀ : ℝ}

private abbrev CircleOneForm := (t : Circle) → TangentSpace (𝓡 1) t →L[ℝ] ℝ
private abbrev arc (K : Representative) (c : Circle) := (tubeArclengthChart K c).symm
private abbrev t₀ : Sp →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ KnotHolonomy.Family.KnotNormalTwoFrame.E2).comp
  arclengthSpatialCoordinates.symm.toContinuousLinearMap

private def arcRead (K : Representative) (c : Circle) (β : CircleOneForm) (t : ℝ) : ℝ :=
  β (arc K c t) (mfderiv 𝓘(ℝ,ℝ) (𝓡 1) (arc K c) t 1)

/-- Integrate the actual longitudinal row along one genuine arclength arc.
The inverse chart is a global smooth map ℝ → Circle even outside its target. -/
private theorem arc_phase (K : Representative) (c : Circle) (β : CircleOneForm)
    (hβ : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2)) :
    ∃ f : Sp → ℝ, ContDiff ℝ ∞ f ∧
      (∀ z v, fderiv ℝ f z v = t₀ v * arcRead K c β (t₀ z)) ∧
      (∀ d z, f (axisDeck d z) = f z) := by
  let g := arcRead K c β
  have hg : ContDiff ℝ ∞ g := by
    let U (t : ℝ) := (⟨t,1⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)
    have hU : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ).tangent ∞ U := by
      have h : ContDiff ℝ ∞ (fun t : ℝ => (t,(1:ℝ))) := contDiff_id.prodMk contDiff_const
      exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ,ℝ))).comp h.contMDiff
    have ha := (tubeArclengthChart_symm_contMDiff K c).contMDiff_tangentMap (m := ∞) (by simp)
    exact contMDiff_iff_contDiff.mp (hβ.comp (ha.comp hU))
  let u := fun t : ℝ => ∫ x in (0:ℝ)..t, g x
  have hu (t : ℝ) : HasDerivAt u (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have hdu : deriv u = g := funext fun t => (hu t).deriv
  have hs : ContDiff ℝ ∞ u :=
    contDiff_infty_iff_deriv.mpr ⟨fun t => (hu t).differentiableAt,by rw [hdu]; exact hg⟩
  refine ⟨u ∘ t₀,hs.comp t₀.contDiff,?_,?_⟩
  · intro z v
    rw [fderiv_comp z (hu _).differentiableAt t₀.differentiableAt,t₀.fderiv,
      ContinuousLinearMap.comp_apply,(hu _).hasFDerivAt.fderiv]
    rfl
  · intro d z
    change u (arclengthSpatialCoordinates.symm (axisDeck d z)).1 =
      u (arclengthSpatialCoordinates.symm z).1
    rw [deck_source_coordinates]

private theorem split_velocity (K : Representative) (c : Circle) (z v : Sp) :
    mfderiv 𝓘(ℝ,Sp) sourceModel (tubeArclengthSpatialChart K c).symm z v =
      (t₀ v • mfderiv 𝓘(ℝ,ℝ) (𝓡 1) (arc K c) (t₀ z) 1,N v) := by
  let C := arclengthSpatialCoordinates
  have hi := (C.symm.differentiableAt (x := z)).mdifferentiableAt
  have hp := (tubeArclengthSourceParam_contMDiff K c).mdifferentiable (by simp) (C.symm z)
  have h := mfderiv_comp_apply z hp hi ((fromTangentSpace (𝕜 := ℝ) z).symm v)
  rw [mfderiv_eq_fderiv,C.symm.fderiv] at h
  change mfderiv 𝓘(ℝ,Sp) sourceModel (tubeArclengthSpatialChart K c).symm z v =
    mfderiv 𝓘(ℝ,ℝ × KnotHolonomy.Family.KnotNormalTwoFrame.E2) sourceModel (tubeArclengthSourceParam K c) (C.symm z)
      ((fromTangentSpace (𝕜 := ℝ) (C.symm z)).symm (C.symm v)) at h
  rw [tubeArclengthSourceParam_mfderiv,← tubeArclengthChart_symm_mfderiv_one] at h
  exact h

private theorem covered_read (B : SmoothConnection K)
    (hn : 0 < n) (hω₀ : (n:ℝ) * ω₀ = (ℓ:ℝ)) (β : CircleOneForm)
    (hr : 0 < R) (hR : R ≤ innerRadius K)
    (hB : NativeCollarNormalForm K B.val ω₀ β R) {z : Sp} (hz : z ∈ D₀ K c R)
    (v : Sp) :
    B.val (coverPoint K n c z) (vel (coverPoint K n c) z v) =
      (-(ℓ:ℝ) * thetaForm (N z) (N v) + t₀ v * arcRead K c β (t₀ z)) • KnotHolonomy.Analysis.SU2AngularConnection.H := by
  let A := tubeArclengthSpatialChart K c
  let y : nativeTubeSourceOpen K :=
    ⟨A.symm z,spatial_region_source K c hR hz.1,hz.2⟩
  let p := coverPoint K n c
  let Φ := axisCover K n c
  have he : (Subtype.val : Complement K → UnitS3) ∘ p =ᶠ[𝓝 z] Φ :=
    Filter.eventuallyEq_of_mem ((D₀_open K c R).mem_nhds hz) fun x hx => axis_projects hn hr hR hx
  have hp : (p z).val = Φ z := he.eq_of_nhds
  have hoff : Φ z ∉ range K := hp ▸ point_not_mem_image (p z)
  let q : Complement K := ⟨Φ z,hoff⟩
  have hq : p z = q := Subtype.ext hp
  let L := mfderiv 𝓘(ℝ,Sp) sourceModel A.symm z
  let J := (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Complement K → UnitS3) q).inverse.comp
    (mfderiv 𝓘(ℝ,Sp) (𝓡 3) Φ z)
  let w := (nativeTubeSourceDerivativeEquiv K y).symm (L v)
  have hcov := actual_cover_differential K n c z y rfl hoff
  have hv : J v = mfderiv sourceModel (𝓡 3) (nativeTubeCoveredParam K n) y w := hcov.2 v
  have hjet : B.val (p z) (vel p z v) = nativeTubeCoveredMatrix K n B.val y w := by
    have hPull := complement_pull_derivative (f := p) (Φ := Φ)
      ((axis_jet hn hr hR hz).1.mdifferentiableAt (by simp)) he
    unfold vel
    rw [hPull,hq]
    change B.val q (J v) = _
    exact congrArg (B.val q) hv
  have hy : ‖y.val.2‖ < R := (spatial_region_data K c hz.1).2
  have hw : nativeTubeSourceDerivativeEquiv K y w = L v :=
    (nativeTubeSourceDerivativeEquiv K y).apply_symm_apply _
  change B.val (p z) (vel p z v) = _
  rw [hjet,nativeTubeCoveredMatrix_collar K n B.val ω₀ β R hB y hy w,hw,
    neg_mul,hω₀]
  change (-(ℓ:ℝ) * thetaForm (N z)
      (mfderiv 𝓘(ℝ,Sp) sourceModel (tubeArclengthSpatialChart K c).symm z v).2 +
    β (arc K c (t₀ z))
      (mfderiv 𝓘(ℝ,Sp) sourceModel (tubeArclengthSpatialChart K c).symm z v).1) • KnotHolonomy.Analysis.SU2AngularConnection.H = _
  rw [split_velocity]
  simp only [map_smul,smul_eq_mul,arcRead]

private theorem meridian_commutes (t : ℝ) :
    (SU2Characters.meridian t : Matrix2) * KnotHolonomy.Analysis.SU2AngularConnection.H = KnotHolonomy.Analysis.SU2AngularConnection.H * (SU2Characters.meridian t : Matrix2) := by
  rw [SU2Characters.meridian_coe, SU2Characters.meridianMatrix_exponential]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [KnotHolonomy.Analysis.SU2AngularConnection.H, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private def developing (ℓ : ℕ) (f : Sp → ℝ) (x : Sp) : SU2 :=
  killingGauge ℓ (N x) * SU2Characters.meridian (f x)

private theorem developing_jet (ℓ : ℕ) {f : Sp → ℝ} (hf : ContDiff ℝ ∞ f)
    {z : Sp} (hz : N z ≠ 0) :
    let M := fun x => (developing ℓ f x).val
    ContDiffAt ℝ ∞ M z ∧ ∀ v,
      fderiv ℝ M z v = M z * ((-(ℓ:ℝ)*thetaForm (N z) (N v) + fderiv ℝ f z v) • KnotHolonomy.Analysis.SU2AngularConnection.H) := by
  intro M
  let k := fun w : KnotHolonomy.Family.KnotNormalTwoFrame.E2 => (killingGauge ℓ w).val
  let P := k ∘ N
  let Q := fun x : Sp => (SU2Characters.meridian (f x)).val
  have hp : ContDiffAt ℝ ∞ P z := (killingGauge_contDiffAt ℓ hz).comp z N.contDiff.contDiffAt
  have hq : ContDiffAt ℝ ∞ Q z := (meridianMatrix_contDiff.comp hf).contDiffAt
  have hH : P z * KnotHolonomy.Analysis.SU2AngularConnection.H = KnotHolonomy.Analysis.SU2AngularConnection.H * P z := circleDiagonal_commutes_H (((normalPhase (N z)) ^ ℓ)⁻¹)
  have hH' : Q z * KnotHolonomy.Analysis.SU2AngularConnection.H = KnotHolonomy.Analysis.SU2AngularConnection.H * Q z := meridian_commutes _
  refine ⟨matrix_contDiffAt_mul_coordinates hp hq,?_⟩
  intro v
  have hdP : fderiv ℝ P z v = (-(ℓ:ℝ) * thetaForm (N z) (N v)) • (KnotHolonomy.Analysis.SU2AngularConnection.H * P z) := by
    unfold P
    rw [fderiv_comp z ((killingGauge_contDiffAt ℓ hz).differentiableAt (by simp))
      N.differentiableAt,N.fderiv,ContinuousLinearMap.comp_apply]
    exact killingGauge_fderiv ℓ hz (N v)
  have hdQ : fderiv ℝ Q z v = (fderiv ℝ f z v) • (KnotHolonomy.Analysis.SU2AngularConnection.H * Q z) := by
    let m := fun t => (SU2Characters.meridian t : Matrix2)
    have hd : HasDerivAt m (KnotHolonomy.Analysis.SU2AngularConnection.H * Q z) (f z) := meridianMatrix_hasDerivAt (f z)
    change fderiv ℝ (m ∘ f) z v = _
    rw [fderiv_comp z hd.differentiableAt (hf.differentiable (by simp) z),
      ContinuousLinearMap.comp_apply,hd.hasFDerivAt.fderiv]
    rfl
  change fderiv ℝ (fun x => P x * Q x) z v =
    (P z * Q z) * ((-(ℓ:ℝ)*thetaForm (N z) (N v) + fderiv ℝ f z v) • KnotHolonomy.Analysis.SU2AngularConnection.H)
  rw [matrix_fderiv_mul_apply (hp.differentiableAt (by simp)) (hq.differentiableAt (by simp)),
    hdP,hdQ,← hH]
  simp only [Matrix.smul_mul,Matrix.mul_smul,mul_assoc,hH',add_smul,mul_add]


private theorem parallel_unscaled (B : SmoothConnection K) (c₀ : Circle)
    (hn : 0 < n) (hω₀ : (n:ℝ)*ω₀ = (ℓ:ℝ)) (β : CircleOneForm)
    (hβ : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2))
    (hr : 0 < R) (hR : R ≤ innerRadius K) (hB : NativeCollarNormalForm K B.val ω₀ β R)
    (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ) (h : Read ρ ψ) :
    ∃ G : Sp → ℍ, ∀ z ∈ D₀ K c₀ R,
      ‖G z‖ = 1 ∧ ContDiffAt ℝ ∞ G z ∧
      (∀ v, fderiv ℝ G z v =
        G z * readA ψ B (coverPoint K n c₀ z) (vel (coverPoint K n c₀) z v)) ∧
      ∀ d : Circle, G (axisDeck d z) = ψ (deckGauge ℓ d).val * G z := by
  obtain ⟨f,hf,hd,hfd⟩ := arc_phase K c₀ β hβ
  rcases h with ⟨_,_,_,hψ,hmul,_,_,_,_,hρ,hg⟩
  have hm (g : SU2) (A : Matrix2) (hA : ρ (ψ A) = A) :
      ψ (g.val*A) = ψ g.val * ψ A := by
    have he : ρ (ψ g.val * ψ A) = g.val*A := by rw [hmul,(hg g).1,hA]
    exact (congrArg ψ he).symm.trans (hψ _)
  let M := fun x => (developing ℓ f x).val
  refine ⟨ψ ∘ M,?_⟩
  intro z hz
  obtain ⟨hM,hD⟩ := developing_jet ℓ hf (show N z ≠ 0 from hz.2)
  refine ⟨?_,ψ.contDiff.contDiffAt.comp _ hM,?_,?_⟩
  · have he := (hg (developing ℓ f z)).2.1
    rw [Quaternion.normSq_eq_norm_mul_self] at he
    change ‖ψ (developing ℓ f z).val‖ = 1
    nlinarith only [he,norm_nonneg (ψ (developing ℓ f z).val)]
  · intro v
    have he : fderiv ℝ M z v =
        M z * B.val (coverPoint K n c₀ z) (vel (coverPoint K n c₀) z v) := by
      rw [hD v,hd,covered_read B hn hω₀ β hr hR hB hz v]
    rw [fderiv_comp z ψ.differentiableAt (hM.differentiableAt (by simp)),
      ψ.fderiv,ContinuousLinearMap.comp_apply,he]
    exact hm (developing ℓ f z) _ (hρ _ (B.property.1 _ _)).1
  · intro d
    have he : developing ℓ f (axisDeck d z) = deckGauge ℓ d * developing ℓ f z := by
      unfold developing
      have hN : N (axisDeck d z) = normalRotation d (N z) := deck_normal d z
      rw [hfd,hN,killingGauge_rotation ℓ d (show N z ≠ 0 from hz.2),mul_assoc]
    change ψ (developing ℓ f (axisDeck d z)).val = _
    rw [he]
    exact hm (deckGauge ℓ d) (developing ℓ f z).val (hg _).1

private theorem parallel_scaled (B : SmoothConnection K)
    (hn : 0 < n) (hω₀ : (n:ℝ)*ω₀ = (ℓ:ℝ)) (β : CircleOneForm)
    (hβ : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2))
    (hr : 0 < R) (hR : R ≤ innerRadius K) (hB : NativeCollarNormalForm K B.val ω₀ β R)
    (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ) (h : Read ρ ψ)
    (hs : 0 < s) (hb : closedBall (0:Sp) (s*2) ⊆ Ω K c R) :
    let π₀ := fun z : Sp => coverPoint K n c (s • z)
    ∃ G : Sp → ℍ,
      (∀ z ∈ W₀ 2, ‖G z‖ = 1) ∧
      (∀ z ∈ W₀ 2, ContDiffAt ℝ ∞ G z) ∧
      (∀ z ∈ W₀ 2, ∀ v, fderiv ℝ G z v = G z * readA ψ B (π₀ z) (vel π₀ z v)) ∧
      ∀ d : deckSubgroup n, ∀ z ∈ W₀ 2,
        G (axisDeck d.val z) = ψ (deckGauge ℓ d.val).val * G z := by
  intro π₀
  obtain ⟨G,hG⟩ := parallel_unscaled B c hn hω₀ β hβ hr hR hB ρ ψ h
  have hg (z) (hz : z ∈ W₀ 2) := hG _ (shrink_good hs hb hz)
  let δs := fun z : Sp => s • z
  have hd : ContDiff ℝ ∞ δs := (s • ContinuousLinearMap.id ℝ Sp).contDiff
  refine ⟨G ∘ δs,fun z hz => (hg z hz).1,fun z hz => (hg z hz).2.1.comp z hd.contDiffAt,?_,?_⟩
  · intro z hz v
    have hδ : HasFDerivAt δs (s • ContinuousLinearMap.id ℝ Sp) z :=
      (hasFDerivAt_id (𝕜 := ℝ) (x := z)).const_smul s
    rw [fderiv_comp z ((hg z hz).2.1.differentiableAt (by simp)) hδ.differentiableAt,
      hδ.fderiv,ContinuousLinearMap.comp_apply]
    change fderiv ℝ G (s • z) (s • v) = _
    rw [(hg z hz).2.2.1 (s • v)]
    exact congrArg (fun w => G (s • z) * readA ψ B (coverPoint K n c (s • z)) w)
      (vel_dilation (coverPoint K n c) s z v (axis_jet hn hr hR (shrink_good hs hb hz)).1).symm
  · intro d z hz
    change G (s • axisDeck d.val z) = ψ (deckGauge ℓ d.val).val * G (s • z)
    rw [← map_smul]
    exact (hg z hz).2.2.2 d.val

private theorem lifted_fiber (hn : 0 < n) (hr : 0 < R) (hR : R ≤ innerRadius K)
    (hs : 0 < s) (hb : closedBall (0:Sp) (s*2) ⊆ Ω K c R)
    {x y : Sp} (hx : x ∈ W₀ 2) (hy : y ∈ W₀ 2)
    (he : coverPoint K n c (s • x) = coverPoint K n c (s • y)) :
    ∃ d : deckSubgroup n, axisDeck d.val x = y := by
  have hx' := shrink_good hs hb hx
  have hy' := shrink_good hs hb hy
  have hp := congrArg (Subtype.val : Complement K → UnitS3) he
  rw [axis_projects hn hr hR hx',axis_projects hn hr hR hy'] at hp
  obtain ⟨d,hd⟩ := (axis_orbit_and_ball n c hR hx'.1 hy'.1 hp).1
  rw [map_smul] at hd
  have h := congrArg (fun z : Sp => s⁻¹ • z) hd
  exact ⟨d,by simpa only [inv_smul_smul₀ hs.ne'] using h⟩

private theorem actual_large (J : FlatConnection K)
    (hn : 0 < n) (hω₀ : (n:ℝ)*ω₀ = (ℓ:ℝ))
    (β : (t : Circle) → TangentSpace (𝓡 1) t →L[ℝ] ℝ)
    (hβ : ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
      (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2))
    (hr : 0 < R) (hR : R ≤ innerRadius K) (hB : NativeCollarNormalForm K J.val.val ω₀ β R)
    (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ) (h : Read ρ ψ)
    (hs : 0 < s) (hb : closedBall (0:Sp) (s*2) ⊆ Ω K c R) :
    ∃ H : Large n ψ J.val (deckSubgroup n),
      Frame.π (Large.F H) = (fun z : Sp => coverPoint K n c (s • z)) ∧
      Large.W H = W₀ 1 := by
  obtain ⟨⟨hπ,hinv,C,hC,hu,hl⟩,⟨b,hpush,hpull⟩⟩ := axis_sheet_and_mass hn hr hR hs hb
  obtain ⟨G,hG,hsG,hD,hdeck⟩ := parallel_scaled J.val hn hω₀ β hβ hr hR hB ρ ψ h hs hb
  let π₀ := fun z : Sp => coverPoint K n c (s • z)
  let F : Frame univ (readA ψ J.val) :=
    Frame.mk (U := univ) (B := readA ψ J.val) (W₀ 2) (W₀_open 2)
      (W₀_connected 2 (by norm_num)) π₀ (fun _ _ => trivial) hπ hinv G hG hsG hD
  let Γ := deckSubgroup n
  let O := fun d : Γ => axisDeck d.val
  let τ := fun d : Γ => deckGauge ℓ d.val
  have hW : Frame.D F ∩ ball (0:Sp) 1 = W₀ 1 := W_cut (r := 1) (t := 2) (by norm_num)
  have hdom (x : Sp) : x ∈ Frame.D F ↔ ‖x‖ < 2 ∧ 0 < ‖N x‖ := by
    change (x ∈ ball (0:Sp) 2 ∧ N x ≠ 0) ↔ _
    rw [mem_ball_zero_iff,norm_pos_iff]
  have hrad (d : Γ) (x : Sp) : ‖N (O d x)‖ = ‖N x‖ := by
    unfold O
    have hN : N (axisDeck d.val x) = normalRotation d.val (N x) := deck_normal d.val x
    rw [hN,normalRotation_norm]
  have hproj (d : Γ) (x : Sp) (_ : x ∈ Frame.D F) : Frame.π F (O d x) = Frame.π F x := by
    change coverPoint K n c (s • axisDeck d.val x) = coverPoint K n c (s • x)
    unfold coverPoint
    rw [← map_smul,axis_cover_deck K n c d]
  have horbit (x : Sp) (hx : x ∈ Frame.D F ∩ ball (0:Sp) 1)
      (y : Sp) (hy : y ∈ Frame.D F ∩ ball (0:Sp) 1) (he : Frame.π F x = Frame.π F y) :
      ∃ d : Γ, O d x = y := lifted_fiber hn hr hR hs hb hx.1 hy.1 he
  have hu' : Forward n π₀ (Frame.D F ∩ ball (0:Sp) 1) C := hW.symm ▸ hu
  have hl' : Backward n π₀ (Frame.D F ∩ ball (0:Sp) 1) C := hW.symm ▸ hl
  have hp' : (patchedConeMeasure K (n:ℝ)).restrict (π₀ '' (Frame.D F ∩ ball (0:Sp) 1)) ≤
      ENNReal.ofReal b • Measure.map π₀ ((volume : Measure Sp).restrict (ball (0:Sp) 1)) := by
    rw [hW]
    exact hpull
  let H : Large n ψ J.val Γ :=
    Large.mk (ν := n) (ψ := ψ) (J := J.val) (Γ := Γ) F (fun z => ‖N z‖)
      axis_radius hdom O τ (fun d e => deck_mult d.val e.val)
      (fun d e => deckGauge_mul ℓ d.val e.val) hrad hproj hdeck horbit
      C hC hu' hl' b hpush hp'
  exact ⟨H,rfl,hW⟩

theorem all_points_from_collar :
    ∀ {K : Representative} {n ℓ : ℕ} {ω₀ : ℝ} (J : FlatConnection K),
    0 < (n:ℝ) → (n:ℝ)*ω₀ = (ℓ:ℝ) →
    (∃ (β : (t : Circle) → TangentSpace (𝓡 1) t →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius K ∧ NativeCollarNormalForm K J.val.val ω₀ β r) →
    ∃ (T : UnitS3 → UnitS3) (Γ : Type) (g : Group Γ) (f : Fintype Γ),
      letI := g;
      letI := f;
      ∀ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
      ∀ q : UnitS3, AtEnd n J.val T Γ ψ q := by
  intro K n ℓ ω₀ J hn hω₀ hcollar
  classical
  have hn₀ : 0 < n := Nat.cast_pos.mp hn
  let _ : Finite (deckSubgroup n) := deckSubgroup_finite hn₀.ne'
  obtain ⟨β,r,hβ,hr,hR,hB⟩ := hcollar
  have hdone (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ) (h : Read ρ ψ) :
      ∀ q : UnitS3, AtEnd n J.val (axisBaseMap K n) (deckSubgroup n) ψ q := by
    intro q
    by_cases hq : q ∈ Set.range K
    · obtain ⟨c₀,rfl⟩ := hq
      obtain ⟨s₀,hs,hb⟩ := shrink_axis K c₀ hr
      obtain ⟨H,hπ,hW⟩ := actual_large J hn₀ hω₀ β hβ hr hR hB ρ ψ h hs hb
      exact axis_finished J H hn₀ hr hR hs hb hπ hW
    · exact ordinary_end hn J.val (axisBaseMap K n) (deckSubgroup n) ρ ψ h
        (⟨q,hq⟩ : Complement K)
  exact ⟨axisBaseMap K n,deckSubgroup n,inferInstance,Fintype.ofFinite _,hdone⟩

private theorem checkedExpected :
  ∀ {K : Representative} {n ℓ : ℕ} {ω₀ : ℝ} (J : FlatConnection K),
    0 < (n:ℝ) → (n:ℝ)*ω₀ = (ℓ:ℝ) →
    (∃ (β : (t : Circle) → TangentSpace (𝓡 1) t →L[ℝ] ℝ) (r : ℝ),
        ContMDiff (𝓡 1).tangent 𝓘(ℝ,ℝ) ∞
          (fun z : TangentBundle (𝓡 1) Circle => β z.proj z.2) ∧
        0 < r ∧ r ≤ innerRadius K ∧ NativeCollarNormalForm K J.val.val ω₀ β r) →
    ∃ (T : UnitS3 → UnitS3) (Γ : Type) (g : Group Γ) (f : Fintype Γ),
      letI := g;
      letI := f;
      ∀ (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
      ∀ q : UnitS3, AtEnd n J.val T Γ ψ q := all_points_from_collar

end KnotHolonomy.ProofExecution20261113.OriginalTheActualAxisGaugeCompletesBothEnds
