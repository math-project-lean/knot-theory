import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections KnotHolonomy.Dots.Development.ReferenceConnection KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Dots.Development.SingularAnalysis.FixedCone KnotHolonomy.Dots.Development.FixedConeBridge KnotHolonomy.Dots.Development.FixedConeFamilyBridge KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood KnotHolonomy.Dots.Development.SphereIntegration KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone KnotHolonomy.Unknotting.DiagramEquivalence KnotHolonomy.FullContracts20261013
open scoped Manifold ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise BigOperators Topology
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Family.KnotBoundaryTorus
open KnotHolonomy.Family
open KnotHolonomy.Dots.Development.SmoothTorusDescent
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 16500000
set_option maxRecDepth 14000
open KnotHolonomy.Dots.Development.BoundaryTransport (planeToTorus)
open KnotHolonomy.Analysis.SU2BoundaryAngular (transportPhase boundaryTransportMatrix)
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover

open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.FullContracts20261013.BoundaryFloerGauge
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open scoped Classical
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open scoped unitInterval
open KnotHolonomy.FullContracts20261013.FloerPerturbations
open KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.Development.GaugeGeometry
open scoped ENNReal NNReal ComplexConjugate
open KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement (act)
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.Geometry

namespace KnotHolonomy.ProofExecution20261113.ActualContinuousValuesAndSixthPowerGradientSlotsGiveAFirstJetMultiplier

universe u

local notation "JetDomain" => EuclideanSpace ℝ (Fin 3)
local notation "JetValue" => PiLp 2 (fun _ : Fin 4 => JetDomain)
local notation "JetBall" => Metric.ball (0 : JetDomain) 1
local notation "JetClosedBall" => Metric.closedBall (0 : JetDomain) 1
local notation "JetVolume" => Measure.restrict (volume : Measure JetDomain) JetBall
local notation "JetHilbert" => Lp JetValue 2 JetVolume
local notation "ScalarValues" => C(↥JetClosedBall, ℝ)

local instance : IsFiniteMeasure JetVolume :=
  isFiniteMeasure_restrict.mpr <|
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : JetDomain) 1).measure_lt_top).ne

local instance : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩

private def valueExtension (u : ScalarValues) (p : JetDomain) : ℝ :=
  if h : p ∈ JetClosedBall then u ⟨p, h⟩ else 0

private theorem valueExtension_memLp (u : ScalarValues) :
    MemLp (valueExtension u) ∞ JetVolume := by
  have hm : Measurable (valueExtension u) := by
    apply measurable_of_restrict_of_restrict_compl (s := JetClosedBall)
      Metric.isClosed_closedBall.measurableSet
    · change Measurable (fun p : ↥JetClosedBall => valueExtension u p.val)
      convert u.continuous.measurable using 1
      funext p
      exact dite_eq_left p.property
    · change Measurable (fun p : ↥JetClosedBallᶜ => valueExtension u p.val)
      convert (measurable_const : Measurable (fun _ : ↥JetClosedBallᶜ => (0 : ℝ))) using 1
      funext p
      exact dite_eq_right p.property
  apply memLp_top_of_bound hm.aestronglyMeasurable ‖u‖
  filter_upwards [] with p
  by_cases hp : p ∈ JetClosedBall
  · simpa [valueExtension, hp] using u.norm_coe_le_norm ⟨p, hp⟩
  · simp [valueExtension, hp]

private def valueLp (u : ScalarValues) : Lp ℝ ∞ JetVolume :=
  (valueExtension_memLp u).toLp (valueExtension u)

private theorem valueLp_ae (u : ScalarValues) :
    ⇑(valueLp u) =ᵐ[JetVolume] valueExtension u :=
  (valueExtension_memLp u).coeFn_toLp

private theorem valueLp_bound (u : ScalarValues) : ‖valueLp u‖ ≤ ‖u‖ := by
  have h : ∀ᵐ p ∂JetVolume, ‖valueLp u p‖ ≤ ‖u‖ := by
    filter_upwards [valueLp_ae u] with p hp
    rw [hp]
    by_cases hx : p ∈ JetClosedBall
    · simpa [valueExtension, hx] using u.norm_coe_le_norm ⟨p, hx⟩
    · simp [valueExtension, hx]
  simpa using Lp.norm_le_of_ae_bound (norm_nonneg u) h

private def valueLift : ScalarValues →L[ℝ] Lp ℝ ∞ JetVolume := by
  let A : ScalarValues →ₗ[ℝ] Lp ℝ ∞ JetVolume :=
    { toFun := valueLp
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [valueLp_ae (u + v), valueLp_ae u, valueLp_ae v,
          Lp.coeFn_add (valueLp u) (valueLp v)] with p huv hu hv hsum
        rw [huv, hsum]
        simp only [Pi.add_apply, hu, hv]
        by_cases hp : p ∈ JetClosedBall <;> simp [valueExtension, hp]
      map_smul' := fun a u => by
        apply Lp.ext
        filter_upwards [valueLp_ae (a • u), valueLp_ae u,
          Lp.coeFn_smul a (valueLp u)] with p hau hu hsmul
        rw [hau]
        change valueExtension (a • u) p = (a • valueLp u) p
        rw [hsmul]
        simp only [Pi.smul_apply, hu]
        by_cases hp : p ∈ JetClosedBall <;> simp [valueExtension, hp] }
  exact A.mkContinuous 1 fun u => by simpa [A] using valueLp_bound u

private def crossJet (g b : JetDomain) : JetValue :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => JetDomain) 0 (fun i => g i • b))

private theorem crossJet_bound (g b : JetDomain) :
    ‖crossJet g b‖ ≤ 2 * ‖g‖ * ‖b‖ := by
  have hb₀ : 0 ≤ ‖g‖ * ‖b‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hi (i : Fin 4) : ‖crossJet g b i‖ ≤ ‖g‖ * ‖b‖ := by
    induction i using Fin.cases with
    | zero => simpa [crossJet, PiLp.toLp_apply] using hb₀
    | succ i =>
        simp only [crossJet, PiLp.toLp_apply, Fin.cases_succ, norm_smul]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le g i) (norm_nonneg b)
  have hsq : ‖crossJet g b‖ ^ 2 ≤ (2 * ‖g‖ * ‖b‖) ^ 2 := calc
    ‖crossJet g b‖ ^ 2 = ∑ i : Fin 4, ‖crossJet g b i‖ ^ 2 :=
      PiLp.norm_sq_eq_of_L2 _ _
    _ ≤ ∑ _i : Fin 4, (‖g‖ * ‖b‖) ^ 2 :=
      Finset.sum_le_sum fun i _ => (sq_le_sq₀ (norm_nonneg _) hb₀).2 (hi i)
    _ = (2 * ‖g‖ * ‖b‖) ^ 2 := by simp; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

private def crossBilinear : JetDomain →L[ℝ] JetDomain →L[ℝ] JetValue := by
  let A := LinearMap.mk₂ ℝ crossJet
    (fun g g' b => PiLp.ext fun i => by
      cases i using Fin.cases with
      | zero => simp [crossJet]
      | succ i => simp [crossJet, add_smul])
    (fun a g b => PiLp.ext fun i => by
      cases i using Fin.cases with
      | zero => simp [crossJet]
      | succ i => simp [crossJet, smul_smul])
    (fun g b b' => PiLp.ext fun i => by
      cases i using Fin.cases with
      | zero => simp [crossJet]
      | succ i => simp [crossJet, smul_add])
    (fun a g b => PiLp.ext fun i => by
      cases i using Fin.cases with
      | zero => simp [crossJet]
      | succ i => simp [crossJet, smul_smul, mul_comm])
  exact A.mkContinuous₂ 2 crossJet_bound

private theorem crossBilinear_bound : ‖crossBilinear‖ ≤ 2 :=
  LinearMap.mkContinuous₂_norm_le _ (by norm_num) crossJet_bound

private def volumeFactor : ENNReal :=
  JetVolume Set.univ ^ ((1 / (2 : ENNReal).toReal) - (1 / (3 : ENNReal).toReal))

private def lowerLp (q : Lp JetValue 3 JetVolume) : JetHilbert :=
  ((Lp.memLp q).mono_exponent (by norm_num : (2 : ENNReal) ≤ 3)).toLp q

private theorem lowerLp_ae (q : Lp JetValue 3 JetVolume) :
    ⇑(lowerLp q) =ᵐ[JetVolume] ⇑q :=
  MemLp.coeFn_toLp _

private theorem lowerLp_bound (q : Lp JetValue 3 JetVolume) :
    ‖lowerLp q‖ ≤ volumeFactor.toReal * ‖q‖ := by
  have hv : volumeFactor ≠ (⊤ : ENNReal) := by
    apply (ENNReal.rpow_lt_top_of_nonneg _ (measure_lt_top _ _).ne).ne
    norm_num
  rw [lowerLp, Lp.norm_toLp, Lp.norm_def]
  calc
    _ ≤ (eLpNorm (⇑q) 3 JetVolume * volumeFactor).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp q).eLpNorm_lt_top.ne hv) <|
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (Lp.aestronglyMeasurable q)
    _ = _ := by rw [ENNReal.toReal_mul, mul_comm]

private def lowerExponent : Lp JetValue 3 JetVolume →L[ℝ] JetHilbert := by
  let A : Lp JetValue 3 JetVolume →ₗ[ℝ] JetHilbert :=
    { toFun := lowerLp
      map_add' := fun q r => by
        apply Lp.ext
        filter_upwards [lowerLp_ae (q + r), lowerLp_ae q, lowerLp_ae r,
          Lp.coeFn_add q r, Lp.coeFn_add (lowerLp q) (lowerLp r)] with p hqr hq hr hsum hsum'
        rw [hqr, hsum, hsum']
        simp only [Pi.add_apply, hq, hr]
      map_smul' := fun a q => by
        apply Lp.ext
        filter_upwards [lowerLp_ae (a • q), lowerLp_ae q,
          Lp.coeFn_smul a q, Lp.coeFn_smul a (lowerLp q)] with p haq hq hsmul hsmul'
        rw [haq]
        change (a • q) p = (a • lowerLp q) p
        rw [hsmul, hsmul']
        simp only [Pi.smul_apply, hq] }
  exact A.mkContinuous volumeFactor.toReal lowerLp_bound

private def scalarHolder : Lp ℝ ∞ JetVolume →L[ℝ] JetHilbert →L[ℝ] JetHilbert :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] JetValue →L[ℝ] JetValue).holderL
    JetVolume ∞ 2 2

local instance : ENNReal.HolderTriple (6 : ENNReal) 6 3 where
  inv_add_inv_eq_inv := by
    have h6 : (6 : ENNReal)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
    have h3 : (3 : ENNReal)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h6, h6⟩) h3).1
    rw [ENNReal.toReal_add h6 h6]
    norm_num [ENNReal.toReal_inv]

private def crossHolder : Lp JetDomain 6 JetVolume →L[ℝ]
    Lp JetDomain 6 JetVolume →L[ℝ] Lp JetValue 3 JetVolume :=
  crossBilinear.holderL JetVolume 6 6 3

private def jetMultiplier (J : JetHilbert →L[ℝ] Lp JetDomain 6 JetVolume) :
    ScalarValues × JetHilbert →L[ℝ] JetHilbert →L[ℝ] JetHilbert :=
  scalarHolder.comp (valueLift.comp (ContinuousLinearMap.fst ℝ ScalarValues JetHilbert)) +
    (((lowerExponent.postcomp (Lp JetDomain 6 JetVolume)).comp crossHolder).bilinearComp
      (J.comp (ContinuousLinearMap.snd ℝ ScalarValues JetHilbert)) J)

private theorem jetMultiplier_ae (J : JetHilbert →L[ℝ] Lp JetDomain 6 JetVolume)
    (u : ScalarValues) (z w : JetHilbert) :
    ⇑(jetMultiplier J (u, z) w) =ᵐ[JetVolume] fun p =>
      valueExtension u p • w p + crossJet (J z p) (J w p) := by
  change ⇑(scalarHolder (valueLp u) w + lowerLp (crossHolder (J z) (J w))) =ᵐ[JetVolume] _
  filter_upwards [Lp.coeFn_add (scalarHolder (valueLp u) w) (lowerLp (crossHolder (J z) (J w))),
    valueLp_ae u, lowerLp_ae (crossHolder (J z) (J w)),
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] JetValue →L[ℝ] JetValue).coeFn_holder (r := 2)
      (valueLp u) w,
    crossBilinear.coeFn_holder (r := 3) (J z) (J w)] with p hp hu hlow hscalar hcross
  rw [hp]
  change scalarHolder (valueLp u) w p + lowerLp (crossHolder (J z) (J w)) p = _
  rw [hlow]
  change (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] JetValue →L[ℝ] JetValue).holder 2
      (valueLp u) w p + crossBilinear.holder 3 (J z) (J w) p = _
  rw [hscalar, hcross]
  change valueLp u p • w p + crossJet (J z p) (J w p) = _
  rw [hu]


theorem the_continuous_value_and_two_six_norm_slots_define_one_bounded_first_jet_multiplier :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let K := Metric.closedBall (0 : E) 1
    let X := C(↥K, ℝ)
    letI : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
    let ext := fun (u : X) (x : E) => if h : x ∈ K then u ⟨x, h⟩ else 0
    let cross := fun (g b : E) => (WithLp.toLp 2
      (Fin.cases (motive := fun _ : Fin 4 => E) 0 (fun i => g i • b)) : V)
    ∀ J : H →L[ℝ] Lp E 6 μ,
      ∃ (c : ℝ) (M : X × H →L[ℝ] H →L[ℝ] H), 0 < c ∧
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) ∧
      (∀ (u : X) (z w : H), ‖M (u,z) w‖ ≤
        (‖u‖ + c * ‖J z‖ * ‖J‖) * ‖w‖) ∧
      (∀ (a : ℝ) (w : H), M (ContinuousMap.const ↥K a, 0) w = a • w) := by
  intro E e V jet _ _ _ _ _ _ _ J
  let c := 1 + 2 * volumeFactor.toReal
  have hc₀ : 0 ≤ volumeFactor.toReal := ENNReal.toReal_nonneg
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, jetMultiplier J, hc, jetMultiplier_ae J, ?_, ?_⟩
  · intro u z w
    have hs : ‖scalarHolder (valueLp u) w‖ ≤ ‖u‖ * ‖w‖ := calc
      _ ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] JetValue →L[ℝ] JetValue)‖ *
          ‖valueLp u‖ * ‖w‖ :=
        ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
      _ ≤ 1 * ‖u‖ * ‖w‖ := by
        gcongr
        · exact ContinuousLinearMap.opNorm_lsmul_le
        · exact valueLp_bound u
      _ = _ := by rw [one_mul]
    have hcross : ‖crossHolder (J z) (J w)‖ ≤ 2 * ‖J z‖ * ‖J w‖ := calc
      _ ≤ ‖crossBilinear‖ * ‖J z‖ * ‖J w‖ :=
        ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
      _ ≤ _ := by gcongr; exact crossBilinear_bound
    change ‖scalarHolder (valueLp u) w + lowerLp (crossHolder (J z) (J w))‖ ≤ _
    calc
      _ ≤ ‖scalarHolder (valueLp u) w‖ + ‖lowerLp (crossHolder (J z) (J w))‖ :=
        norm_add_le _ _
      _ ≤ ‖u‖ * ‖w‖ + volumeFactor.toReal * (2 * ‖J z‖ * ‖J w‖) :=
        add_le_add hs <| (lowerLp_bound _).trans <| mul_le_mul_of_nonneg_left hcross hc₀
      _ ≤ ‖u‖ * ‖w‖ + volumeFactor.toReal * (2 * ‖J z‖ * (‖J‖ * ‖w‖)) := by
        gcongr
        exact J.le_opNorm w
      _ = (‖u‖ + (2 * volumeFactor.toReal) * ‖J z‖ * ‖J‖) * ‖w‖ := by ring
      _ ≤ _ := by
        gcongr
        dsimp [c]
        linarith
  · intro a w
    apply Lp.ext
    have hb : ∀ᵐ p ∂JetVolume, p ∈ JetBall :=
      ae_restrict_mem Metric.isOpen_ball.measurableSet
    have hz : ⇑(J 0) =ᵐ[JetVolume] (0 : JetDomain → JetDomain) := by
      rw [map_zero]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [jetMultiplier_ae J (ContinuousMap.const ↥JetClosedBall a) 0 w,
      Lp.coeFn_smul a w, hb, hz] with p hm hw hp hzero
    have hk : p ∈ JetClosedBall := Metric.ball_subset_closedBall hp
    rw [hm, hw]
    change J 0 p = (0 : JetDomain) at hzero
    have hjet0 : jet (fun _ => (0 : E)) p = (0 : V) := by
      apply PiLp.ext
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · change fderiv ℝ (fun _ : E => (0 : E)) p (e i) = 0
        simp
    have hcross0 : crossJet 0 (J w p) = jet (fun _ => (0 : E)) p := by
      rw [hjet0]
      apply PiLp.ext
      intro i
      cases i using Fin.cases <;> simp [crossJet]
    change valueExtension (ContinuousMap.const ↥JetClosedBall a) p • w p +
      crossJet (J 0 p) (J w p) = a • w p
    rw [hzero, hcross0, hjet0, add_zero]
    simp [valueExtension, hk]


end KnotHolonomy.ProofExecution20261113.ActualContinuousValuesAndSixthPowerGradientSlotsGiveAFirstJetMultiplier
