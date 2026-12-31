import KnotHolonomy.ProofExecution20261113.FourGaugeRowsControlTheirActualSixthNormBeforeTheirFullDerivativeNorm
import KnotHolonomy.ProofExecution20261113.OriginalASDReferenceHasItsActualPerturbedEndRestrictions
import KnotHolonomy.ProofExecution20261113.NativeBoundaryNormalFormDescentAndHessian
import KnotHolonomy.ProofExecution20261113.OriginalASDDiagonalBoundaryHasItsActualMeridionalCartanInvariants
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.TheClosedSecondJetProductActsAssociativelyOnEveryActualFreeFirstJet
import KnotHolonomy.ProofExecution20261113.ActualContinuousValuesAndSixthPowerGradientSlotsGiveAFirstJetMultiplier
import KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
import KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
import KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
import KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
import KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
import KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
import KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
import KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference
import KnotHolonomy.ProofExecution20261113.OnTheUnitBallEverySmoothJetSubspaceHasItsTrueSixthPowerLimitReading
import KnotHolonomy.ProofExecution20261113.TheScalarGaugeActionMultipliesTheOriginalFirstJetWithItsTrueLeibnizRule
import KnotHolonomy.ProofExecution20261113.TheActualLeibnizActionGivesAUnitalProductAndAModuleOnTheTwoClosedBallSpaces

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
open KnotHolonomy.ProofExecution20261113.FourGaugeRowsControlTheirActualSixthNormBeforeTheirFullDerivativeNorm
open KnotHolonomy.ProofExecution20261113.TheClosedSecondJetProductActsAssociativelyOnEveryActualFreeFirstJet
open KnotHolonomy.ProofExecution20261113.ActualContinuousValuesAndSixthPowerGradientSlotsGiveAFirstJetMultiplier
open KnotHolonomy.ProofExecution20261113.TheRepresentedSixNormBoundGivesTheCanonicalLinearReadingOnTheWholeJetClosure
open KnotHolonomy.ProofExecution20261113.TheCompactReflectionAndSharpThreeDimensionalExponentControlFirstJetsWithoutBoundaryData
open KnotHolonomy.ProofExecution20261113.AFirstOrderTwoSampleReflectionProducesACompactExtensionOnTheTrueThreeBall
open KnotHolonomy.ProofExecution20261113.TheTwoRadialReflectionsControlActualThreeBallVolumeAndRemainInsideTheBall
open KnotHolonomy.ProofExecution20261113.TheActualReflectedCollarCarriesTheFullInteriorEnergyWithBoundedDistortion
open KnotHolonomy.ProofExecution20261113.TheReflectedExtensionBoundsItsEntireDerivativeEnergyByTheInteriorFirstJet
open KnotHolonomy.ProofExecution20261113.TheTrueFirstJetOnEveryThreeBallHasTheExactHilbertNormAndFaithfulValue
open KnotHolonomy.ProofExecution20261113.TheTrueUnitBallJetsGiveTheCriticalSixthPowerEstimateForEverySmoothDifference
open KnotHolonomy.ProofExecution20261113.OnTheUnitBallEverySmoothJetSubspaceHasItsTrueSixthPowerLimitReading
open KnotHolonomy.ProofExecution20261113.TheScalarGaugeActionMultipliesTheOriginalFirstJetWithItsTrueLeibnizRule
open KnotHolonomy.ProofExecution20261113.TheActualLeibnizActionGivesAUnitalProductAndAModuleOnTheTwoClosedBallSpaces

namespace KnotHolonomy.ProofExecution20261113.TheActualBallGaugeEquationForcesUniformSecondJetBoundsAndStrongDifferenceControl

universe u

private theorem lp_norm_le_of_ae_smul {α Y : Type*} [MeasurableSpace α]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {μ : Measure α}
    {p : ENNReal} [Fact (1 ≤ p)] (a z : Lp Y p μ) (u : α → ℝ) (C : ℝ)
    (ha : ⇑a =ᵐ[μ] fun x => u x • z x) (hu : ∀ x, ‖u x‖ ≤ C) :
    ‖a‖ ≤ C * ‖z‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ha] with x hx
  rw [show a x = u x • z x from hx, norm_smul]
  exact mul_le_mul_of_nonneg_right (hu x) (norm_nonneg _)

private theorem lp_difference_le_of_ae_smul {α Y : Type*} [MeasurableSpace α]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {μ : Measure α}
    {p : ENNReal} [Fact (1 ≤ p)] (a b mid z w : Lp Y p μ) (u v : α → ℝ) (C D : ℝ)
    (ha : ⇑a =ᵐ[μ] fun x => u x • z x) (hmid : ⇑mid =ᵐ[μ] fun x => v x • z x)
    (hb : ⇑b =ᵐ[μ] fun x => v x • w x)
    (huv : ∀ x, ‖u x - v x‖ ≤ C) (hv : ∀ x, ‖v x‖ ≤ D) :
    ‖a - b‖ ≤ C * ‖z‖ + D * ‖z - w‖ := by
  have hFirst : ⇑(a - mid) =ᵐ[μ] fun x => (u x - v x) • z x := by
    filter_upwards [Lp.coeFn_sub a mid, ha, hmid] with x hx hax hmx
    change (a - mid) x = a x - mid x at hx
    change a x = u x • z x at hax
    change mid x = v x • z x at hmx
    rw [hx, hax, hmx, sub_smul]
  have hSecond : ⇑(mid - b) =ᵐ[μ] fun x => v x • (z - w) x := by
    filter_upwards [Lp.coeFn_sub mid b, Lp.coeFn_sub z w, hmid, hb] with x hx hzw hmx hbx
    change (mid - b) x = mid x - b x at hx
    change (z - w) x = z x - w x at hzw
    change mid x = v x • z x at hmx
    change b x = v x • w x at hbx
    rw [hx, hzw, hmx, hbx, smul_sub]
  calc
    ‖a - b‖ = ‖(a - mid) + (mid - b)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖a - mid‖ + ‖mid - b‖ := norm_add_le _ _
    _ ≤ C * ‖z‖ + D * ‖z - w‖ := add_le_add
      (lp_norm_le_of_ae_smul _ _ _ _ hFirst huv) (lp_norm_le_of_ae_smul _ _ _ _ hSecond hv)

theorem the_actual_free_ball_leibniz_operator_controls_gauge_rows_and_their_differences_without_a_smallness_hypothesis :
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
    let d := fun (i : Fin 3) (f : E → ℝ) (p : E) => fderiv ℝ f p (e i)
    let grad := fun (f : E → ℝ) (p : E) =>
      (WithLp.toLp 2 (fun i : Fin 3 => d i f p) : E)
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    let S := {q : X × H | ∃ f : E → ℝ, ContDiff ℝ 2 f ∧
      (∀ x : ↥K, q.1 x = f x.val) ∧ (⇑q.2 =ᵐ[μ] jet (grad f))}
    ∀ W : Submodule ℝ H, (W : Set H) ⊆ Z → closure (W : Set H) = closure Z →
      let S₀ := closure S
      let Z₀ := closure Z
      ∃ (J : H →L[ℝ] Lp E 6 μ) (c : ℝ) (M : X × H →L[ℝ] H →L[ℝ] H), 0 < c ∧
      (∀ z ∈ Z₀, ⇑(J z) =ᵐ[μ] fun p => z p 0) ∧
      (∀ (u : X) (z w : H), ⇑(M (u,z) w) =ᵐ[μ] fun p =>
        ext u p • w p + cross (J z p) (J w p)) ∧
      (∀ (u : X) (z w : H), ‖M (u,z) w‖ ≤
        (‖u‖ + c * ‖J z‖ * ‖J‖) * ‖w‖) ∧
      (∀ (a : ℝ) (w : H), M (ContinuousMap.const ↥K a, 0) w = a • w) ∧
      (∀ q ∈ S₀, ∀ w ∈ Z₀, M q w ∈ Z₀ ∧
        (⇑(J (M q w)) =ᵐ[μ] fun p => ext q.1 p • J w p)) ∧
      (∀ q ∈ S₀, ∀ r ∈ S₀, ∀ z ∈ Z₀, ∀ w ∈ Z₀,
        ‖J (M q z - M r w)‖ ≤
          ‖q.1 - r.1‖ * (‖J‖ * ‖z‖) + ‖r.1‖ * (‖J‖ * ‖z - w‖)) ∧
      let row := fun (B₀ : ℝ) (u : Fin 4 → X × H) (a : Fin 4 → Fin 4 → H) =>
        (∀ i, u i ∈ S₀ ∧ ‖(u i).1‖ ≤ 1) ∧ (∀ i j, a i j ∈ Z₀ ∧ ‖a i j‖ ≤ B₀) ∧
        ∀ i, (u i).2 = ∑ j, M (u j) (a i j)
      let d := fun (B₀ e f : ℝ) => 4 * ‖J‖ * (e * B₀ + f)
      ∀ B₀ : ℝ, 0 ≤ B₀ → ∀ (u : Fin 4 → X × H) (a : Fin 4 → Fin 4 → H), row B₀ u a →
        (∀ i, ‖J (u i).2‖ ≤ d B₀ 1 0 ∧
          ‖(u i).2‖ ≤ 4 * ((1 + c * d B₀ 1 0 * ‖J‖) * B₀)) ∧
        ∀ (v : Fin 4 → X × H) (b : Fin 4 → Fin 4 → H), row B₀ v b →
          ∀ e f : ℝ, 0 ≤ e → 0 ≤ f →
          (∀ j, ‖(u j).1 - (v j).1‖ ≤ e) → (∀ i j, ‖a i j - b i j‖ ≤ f) →
          ∀ i, ‖J ((u i).2 - (v i).2)‖ ≤ d B₀ e f ∧
            ‖(u i).2 - (v i).2‖ ≤ 4 * ((e + c * d B₀ e f * ‖J‖) * B₀ +
              (1 + c * d B₀ 1 0 * ‖J‖) * f) := by
  intro E e V jet B μ H K X ext cross d grad Z S W hW hZ S₀ Z₀
  let : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
  obtain ⟨J, c, M, hc, hRead, hApply, hBound, hConstant, _, _, _, _, _, hClosure⟩ :=
    the_actual_leibniz_operator_gives_the_same_closed_product_and_the_first_jet_module W hW hZ
  have hZero : (0 : H) ∈ Z₀ := subset_closure (hW W.zero_mem)
  have hProduct : ∀ q ∈ S₀, ∀ w ∈ Z₀, M q w ∈ Z₀ ∧
      (⇑(J (M q w)) =ᵐ[μ] fun p => ext q.1 p • J w p) := by
    intro q hq w hw
    have hMem : M q w ∈ Z₀ := (hClosure q hq).2.1 w hw
    refine ⟨hMem, ?_⟩
    filter_upwards [hRead (M q w) hMem, hApply q.1 q.2 w, hRead w hw] with p hp hMul hwp
    change J (M q w) p = (M q w) p 0 at hp
    change (M q w) p = ext q.1 p • w p + cross (J q.2 p) (J w p) at hMul
    change J w p = w p 0 at hwp
    rw [hp, hMul, PiLp.add_apply, PiLp.smul_apply, ← hwp]
    simp [cross]
  have hExt : ∀ (x : X) p, ‖ext x p‖ ≤ ‖x‖ := by
    intro x p
    by_cases hp : p ∈ K
    · simpa [ext, hp] using ContinuousMap.norm_coe_le_norm x (⟨p, hp⟩ : ↥K)
    · simpa only [ext, dite_eq_right hp, norm_zero] using norm_nonneg x
  have hExtSub : ∀ (x y : X) p, ext x p - ext y p = ext (x - y) p := by
    intro x y p
    by_cases hp : p ∈ K
    · simpa only [ext, dite_eq_left hp] using
        (show x ⟨p, hp⟩ - y ⟨p, hp⟩ = (x - y) ⟨p, hp⟩ from rfl)
    · simp [ext, hp]
  have hDiff : ∀ q ∈ S₀, ∀ r ∈ S₀, ∀ z ∈ Z₀, ∀ w ∈ Z₀,
      ‖J (M q z - M r w)‖ ≤
        ‖q.1 - r.1‖ * (‖J‖ * ‖z‖) + ‖r.1‖ * (‖J‖ * ‖z - w‖) := by
    intro q hq r hr z hz w hw
    have hLp :
        ‖J (M q z) - J (M r w)‖ ≤ ‖q.1 - r.1‖ * ‖J z‖ + ‖r.1‖ * ‖J z - J w‖ :=
      lp_difference_le_of_ae_smul (J (M q z)) (J (M r w)) (J (M r z)) (J z) (J w)
        (ext q.1) (ext r.1) ‖q.1 - r.1‖ ‖r.1‖ (hProduct q hq z hz).2
        (hProduct r hr z hz).2 (hProduct r hr w hw).2
        (fun p => by rw [hExtSub]; exact hExt (q.1 - r.1) p) (hExt r.1)
    have hJDiff : ‖J z - J w‖ ≤ ‖J‖ * ‖z - w‖ := by
      simpa only [map_sub] using J.le_opNorm (z - w)
    rw [map_sub]
    exact hLp.trans (add_le_add
      (mul_le_mul_of_nonneg_left (J.le_opNorm z) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hJDiff (norm_nonneg _)))
  refine ⟨J, c, M, hc, hRead, hApply, hBound, hConstant, hProduct, hDiff, ?_⟩
  exact the_same_four_component_equations_bound_the_critical_slots_first_and_the_whole_jets_second
    X H (Lp E 6 μ) S₀ Z₀ J c M hc hZero hBound hDiff

end KnotHolonomy.ProofExecution20261113.TheActualBallGaugeEquationForcesUniformSecondJetBoundsAndStrongDifferenceControl
