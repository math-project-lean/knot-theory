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

namespace KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot

universe u

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev JetValue := PiLp 2 (fun _ : Fin 4 => Space)
private abbrev Ball := Metric.ball (0 : Space) 1
private abbrev ballMeasure := (volume : Measure Space).restrict Ball
private abbrev JetLp := Lp JetValue 2 ballMeasure

private abbrev direction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space → F) (i : Fin 3) (p : Space) : F :=
  fderiv ℝ f p (EuclideanSpace.single i (1 : ℝ))

private abbrev firstJet (b : Space → Space) (p : Space) : JetValue :=
  WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => Space) (b p) (fun i => direction b i p))

private abbrev smoothJets : Set JetLp :=
  {z | ∃ b : Space → Space, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[ballMeasure] firstJet b)}

private def slot (j : Fin 4) : JetLp →L[ℝ] Lp Space 2 ballMeasure :=
  (PiLp.proj 2 (fun _ : Fin 4 => Space) j).compLpL 2 ballMeasure

private theorem slot_ae (j : Fin 4) (z : JetLp) :
    (⇑(slot j z) : Space → Space) =ᵐ[ballMeasure] fun p => z p j := by
  exact (PiLp.proj 2 (fun _ : Fin 4 => Space) j : JetValue →L[ℝ] Space).coeFn_compLpL z

private theorem slot_pairing (j : Fin 4) {ψ : Space → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    (∀ z : JetLp, Integrable (fun p => ψ p • z p j) ballMeasure) ∧
      Continuous (fun z : JetLp => ∫ p, ψ p • z p j ∂ballMeasure) := by
  let _ : ENNReal.HolderTriple 2 2 1 := ⟨by
    change (((2 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹) = ((1 : ℝ≥0) : ℝ≥0∞)⁻¹
    rw [← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
      ← ENNReal.coe_inv (by norm_num : (1 : ℝ≥0) ≠ 0)]
    norm_cast
    norm_num⟩
  have hψLp : MemLp ψ 2 ballMeasure := hψ.memLp_of_hasCompactSupport hψc
  let scalarAction : ℝ →L[ℝ] Space →L[ℝ] Space := ContinuousLinearMap.lsmul ℝ ℝ
  let mul : JetLp →L[ℝ] Lp Space 1 ballMeasure :=
    (scalarAction.holderL ballMeasure 2 2 1 (hψLp.toLp ψ)).comp (slot j)
  have hMul (z : JetLp) :
      (⇑(mul z) : Space → Space) =ᵐ[ballMeasure] fun p => ψ p • z p j := by
    filter_upwards [scalarAction.coeFn_holder (r := 1) (hψLp.toLp ψ) (slot j z),
      hψLp.coeFn_toLp, slot_ae j z] with p h₁ h₂ h₃
    change scalarAction.holder 1 (hψLp.toLp ψ) (slot j z) p =
      ψ p • z p j
    rw [h₁, h₂, h₃]
    rfl
  refine ⟨fun z => (memLp_one_iff_integrable.mp (Lp.memLp (mul z))).congr (hMul z), ?_⟩
  have hIntegral (z : JetLp) :
      (∫ p, mul z p ∂ballMeasure) = ∫ p, ψ p • z p j ∂ballMeasure :=
    integral_congr_ae (hMul z)
  simp_rw [← hIntegral]
  exact MeasureTheory.continuous_integral.comp mul.continuous

private theorem smooth_integration_by_parts (b : Space → Space) (hb : ContDiff ℝ 1 b)
    (i : Fin 3) {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ Ball) :
    (∫ p, φ p • direction b i p ∂ballMeasure) =
      -(∫ p, direction φ i p • b p ∂ballMeasure) := by
  have hDφ : Continuous (direction φ i) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDb : Continuous (direction b i) :=
    (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφc : HasCompactSupport (direction φ i) := hφc.fderiv_apply ℝ _
  have hDφB : tsupport (direction φ i) ⊆ Ball :=
    (tsupport_fderiv_apply_subset ℝ _).trans hφB
  have h₁ : Integrable (fun p => direction φ i p • b p) volume :=
    (hDφ.smul hb.continuous).integrable_of_hasCompactSupport hDφc.smul_right
  have h₂ : Integrable (fun p => φ p • direction b i p) volume :=
    (hφ.continuous.smul hDb).integrable_of_hasCompactSupport hφc.smul_right
  have h₃ : Integrable (fun p => φ p • b p) volume :=
    (hφ.continuous.smul hb.continuous).integrable_of_hasCompactSupport hφc.smul_right
  have hLeft : (∫ p, φ p • direction b i p ∂ballMeasure) = ∫ p, φ p • direction b i p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hp (hφB hs)), zero_smul]
  have hRight : (∫ p, direction φ i p • b p ∂ballMeasure) = ∫ p, direction φ i p • b p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (fun hs => hp (hDφB hs)), zero_smul]
  rw [hLeft, hRight]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h₁ h₂ h₃
    (fun p _ => hφ.differentiable (by simp) p) (fun p _ => hb.differentiable (by simp) p)

private abbrev WeakDerivatives (z : JetLp) : Prop :=
  ∀ (i : Fin 3) (φ : Space → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ball →
    Integrable (fun p => φ p • z p i.succ) ballMeasure ∧
    Integrable (fun p => direction φ i p • z p 0) ballMeasure ∧
    (∫ p, φ p • z p i.succ ∂ballMeasure) =
      -(∫ p, direction φ i p • z p 0 ∂ballMeasure)

private theorem weak_derivatives_of_mem_closure {z : JetLp} (hz : z ∈ closure smoothJets) :
    WeakDerivatives z := by
  intro i φ hφ hφc hφB
  obtain ⟨hLeftInt, hLeftCont⟩ := slot_pairing i.succ hφ.continuous hφc
  obtain ⟨hRightInt, hRightCont⟩ := slot_pairing 0
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const : Continuous (direction φ i))
    (hφc.fderiv_apply ℝ _)
  let testLeft := fun w : JetLp => ∫ p, φ p • w p i.succ ∂ballMeasure
  let testRight := fun w : JetLp => -(∫ p, direction φ i p • w p 0 ∂ballMeasure)
  have hOnSmooth : smoothJets ⊆ {w : JetLp | testLeft w = testRight w} := by
    rintro w ⟨b, hb, hRep⟩
    change testLeft w = testRight w
    have hLeft : testLeft w = ∫ p, φ p • direction b i p ∂ballMeasure :=
      integral_congr_ae (hRep.mono fun p hp => congrArg (fun v : JetValue => φ p • v i.succ) hp)
    have hRight : testRight w = -(∫ p, direction φ i p • b p ∂ballMeasure) := by
      apply congrArg Neg.neg
      exact integral_congr_ae (hRep.mono fun p hp => congrArg (fun v : JetValue => direction φ i p • v 0) hp)
    exact hLeft.trans ((smooth_integration_by_parts b hb i hφ hφc hφB).trans hRight.symm)
  exact ⟨hLeftInt z, hRightInt z, closure_minimal hOnSmooth
    (isClosed_eq hLeftCont hRightCont.neg) hz⟩

private theorem weak_derivatives_determined_by_value {z w : JetLp}
    (hz : WeakDerivatives z) (hw : WeakDerivatives w)
    (hValue : ∀ᵐ p ∂ballMeasure, z p 0 = w p 0) : z = w := by
  have hSlot (j : Fin 4) (v : JetLp) :
      MemLp (fun p => v p j) 2 ballMeasure :=
    (memLp_congr_ae (slot_ae j v)).mp (Lp.memLp (slot j v))
  have hDerivative (i : Fin 3) : ∀ᵐ p ∂ballMeasure, z p i.succ = w p i.succ := by
    let diff := fun p => z p i.succ - w p i.succ
    have hDiff : MemLp diff 2 ballMeasure := (hSlot i.succ z).sub (hSlot i.succ w)
    have hLocal : LocallyIntegrableOn diff Ball ballMeasure :=
      (hDiff.locallyIntegrable (by norm_num)).locallyIntegrableOn Ball
    have hSep : ∀ (φ : Space → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ball → (∫ p, φ p • diff p ∂ballMeasure) = 0 := by
      intro φ hφ hφc hφB
      obtain ⟨hzInt, _, hzTest⟩ := hz i φ hφ hφc hφB
      obtain ⟨hwInt, _, hwTest⟩ := hw i φ hφ hφc hφB
      have hEqual : (∫ p, direction φ i p • z p 0 ∂ballMeasure) =
          ∫ p, direction φ i p • w p 0 ∂ballMeasure :=
        integral_congr_ae (hValue.mono fun p hp => congrArg (direction φ i p • ·) hp)
      simp_rw [diff, smul_sub]
      rw [integral_sub hzInt hwInt, hzTest, hwTest, hEqual, sub_self]
    have hZero := Metric.isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLocal hSep
    filter_upwards [hZero, ae_restrict_mem (μ := (volume : Measure Space))
      (Metric.isOpen_ball : IsOpen Ball).measurableSet] with p hp hpB
    exact sub_eq_zero.mp (hp hpB)
  have hAll : ∀ᵐ p ∂ballMeasure, ∀ i : Fin 3, z p i.succ = w p i.succ :=
    ae_all_iff.mpr hDerivative
  apply Lp.ext
  filter_upwards [hValue, hAll] with p hp hDp
  apply PiLp.ext
  intro j
  exact Fin.cases hp hDp j
theorem the_true_compactly_supported_weak_derivative_recovers_every_free_first_jet_from_its_value :
  let E := EuclideanSpace ℝ (Fin 3)
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let V := PiLp 2 (fun _ : Fin 4 => E)
    let jet := fun (b : E → E) (p : E) =>
      (WithLp.toLp 2 (Fin.cases (motive := fun _ : Fin 4 => E)
        (b p) (fun i => fderiv ℝ b p (e i))) : V)
    let B := Metric.ball (0 : E) 1
    let μ := (volume : Measure E).restrict B
    let H := Lp V 2 μ
    let Z := {z : H | ∃ b : E → E, ContDiff ℝ 1 b ∧ (⇑z =ᵐ[μ] jet b)}
    ∀ z ∈ closure Z, ∀ w ∈ closure Z,
      (
      ∀ (i : Fin 3) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ B →
        Integrable (fun p => φ p • z p i.succ) μ ∧
        Integrable (fun p => fderiv ℝ φ p (e i) • z p 0) μ ∧
        (∫ p, φ p • z p i.succ ∂μ) = -∫ p, fderiv ℝ φ p (e i) • z p 0 ∂μ) ∧
      (z = w ↔ ∀ᵐ p ∂μ, z p 0 = w p 0) := by
  dsimp only
  intro z hz w hw
  have hWeak := weak_derivatives_of_mem_closure hz
  refine ⟨hWeak, ?_⟩
  exact ⟨fun h => h ▸ Eventually.of_forall (fun _ => rfl),
    weak_derivatives_determined_by_value hWeak (weak_derivatives_of_mem_closure hw)⟩

end KnotHolonomy.ProofExecution20261113.TheFreeFirstJetClosureHasTheActualInteriorWeakDerivativesAndAFaithfulValueSlot
