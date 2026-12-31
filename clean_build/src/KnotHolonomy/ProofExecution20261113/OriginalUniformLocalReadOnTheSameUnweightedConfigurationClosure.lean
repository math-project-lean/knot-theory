import KnotHolonomy.ProofExecution20261113.OriginalTheClosedGraphOfEachContinuousLocalTensorReadControlsTheFullUniformApproximation
import KnotHolonomy.ProofExecution20261113.AdjointCoreSubspace

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
set_option maxRecDepth 48000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AdjointCoreSubspace OriginalTheClosedGraphOfEachContinuousLocalTensorReadControlsTheFullUniformApproximation

namespace KnotHolonomy.ProofExecution20261113.OriginalUniformLocalReadOnTheSameUnweightedConfigurationClosure

universe u

-- The carrier identification changes only the proof of membership.
private theorem same_carrier_isometry
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (X : Submodule ℝ H) (D : Set H) (h : (X : Set H) = D) :
    ∃ e : ↥D ≃ᵢ ↥X, ∀ x : ↥D, (e x).val = x.val := by
  subst D
  exact ⟨IsometryEquiv.refl _, fun _ => rfl⟩

private theorem complete_closed_carrier
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (X : Submodule ℝ H) (D : Set H) (h : (X : Set H) = D)
    (hc : IsClosed D) : CompleteSpace ↥X := by
  have hx : IsClosed (X : Set H) := h.symm ▸ hc
  exact completeSpace_coe_iff_isComplete.mpr hx.isComplete

-- Evaluation here takes values in L², before choosing any representative.
private theorem first_coordinate
    {P : Type*} [MeasurableSpace P] (μ : Measure P) (k : ℕ)
    (Z : Fin (k + 1) → Type)
    [∀ j, NormedAddCommGroup (Z j)] [∀ j, NormedSpace ℝ (Z j)]
    (X : Submodule ℝ (PiLp 2 (fun j => Lp (Z j) 2 μ))) :
    ∃ A : ↥X →L[ℝ] Lp (Z 0) 2 μ, ∀ x : ↥X, A x = x.val 0 := by
  let π₀ := PiLp.proj (𝕜 := ℝ) 2 (fun j => Lp (Z j) 2 μ) (0 : Fin (k + 1))
  exact ⟨π₀.comp X.subtypeL, fun _ => rfl⟩

theorem all_continuous_linear_tensor_readings_on_one_physical_window_have_the_same_uniform_core_estimate :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let zero := fun x : S.Configuration => ASDDomains.zeroJet E J S.atlas
      S.metricData.metric S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) x
    ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (K : Set E4) (q : E4 → P) (L : E4 → CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 0 →L[ℝ] F),
    let μ₀ := (volume : Measure E4).restrict K
    let val := fun (x : S.Configuration) z => L z (zero x (q z))
    IsCompact K → K ⊆ closure (interior K) →
    (∀ p : P → Prop, (∀ᵐ a ∂S.measure, p a) → ∀ᵐ z ∂μ₀, p (q z)) →
    (∀ x, ∃ f : E4 → F, ContinuousOn f K ∧ (f =ᵐ[μ₀] val x)) →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (x y : S.Configuration) (f g : E4 → F), ContinuousOn f K → ContinuousOn g K →
      (f =ᵐ[μ₀] val x) → (g =ᵐ[μ₀] val y) →
      ∀ z ∈ K, ‖f z - g z‖ ≤ C * dist x y := by
  intro Knot disk ν omega S G E J P zero F _ _ _ K q L μ₀ val hK hd hq hr
  let : MeasurableSpace P := borel _
  let d := S.order - 1
  let Z := fun j : Fin (d + 1) =>
    CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val
  let D := ASDDomains.SobolevJetSet E J S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 d
  let X := sobolevSubmodule E J S.atlas S.metricData.metric S.measure
    S.reference.val.val S.nativeAdjoint 1 d
  have hX : (X : Set (ASDDomains.JetSpace S.measure 1 d)) = D :=
    sobolevSubmodule_carrier E J S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 d
  have hc : IsClosed D := by
    unfold D ASDDomains.SobolevJetSet
    exact isClosed_closure
  let : CompleteSpace ↥X := complete_closed_carrier X D hX hc
  obtain ⟨e, he⟩ := same_carrier_isometry X D hX
  obtain ⟨A, hA⟩ := first_coordinate S.measure d Z X
  have ha (x : S.Configuration) : A (e x) = zero x := by
    rw [hA, he]
    rfl
  have hb (y : ↥X) : zero (e.symm y) = A y := by
    rw [← ha, e.apply_symm_apply]
  have reps (y : ↥X) : ∃ f : E4 → F, ContinuousOn f K ∧
      (f =ᵐ[μ₀] fun z => L z (A y (q z))) := by
    rw [← hb y]
    exact hr (e.symm y)
  obtain ⟨C, hC, hbound⟩ :=
    the_actual_continuous_window_read_of_a_linear_zero_jet_is_uniformly_lipschitz_on_its_closed_domain
      ↥X P S.measure (Z 0) F A K q L hK hd hq reps
  refine ⟨C, hC, ?_⟩
  intro x y f g hfc hgc hfe hge z hz
  have fx : f =ᵐ[μ₀] fun w => L w (A (e x) (q w)) := by
    rw [ha x]
    exact hfe
  have gy : g =ᵐ[μ₀] fun w => L w (A (e y) (q w)) := by
    rw [ha y]
    exact hge
  have hbnd := hbound (e x) (e y) f g hfc hgc fx gy z hz
  rw [e.dist_eq] at hbnd
  exact hbnd

end KnotHolonomy.ProofExecution20261113.OriginalUniformLocalReadOnTheSameUnweightedConfigurationClosure
