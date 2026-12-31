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

namespace KnotHolonomy.ProofExecution20261113.TheThreeComponentCoulombActionRealizesTheBilateralImplicitCorrectionWithItsTrueProjection

universe u

private theorem coordinate_projection
    {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R : H →L[ℝ] H) (hR : ∀ z, R (R z) = R z) :
    ∃ P : (Fin 3 → H) →L[ℝ] (Fin 3 → H),
      (∀ a i, P a i = R (a i)) ∧
      (∀ a, P (P a) = P a) ∧
      (∀ a, ‖P a‖ ≤ ‖R‖ * ‖a‖) := by
  let P : (Fin 3 → H) →L[ℝ] (Fin 3 → H) :=
    ContinuousLinearMap.pi (fun i => R.comp (ContinuousLinearMap.proj i))
  have hCoord (a : Fin 3 → H) (i : Fin 3) : P a i = R (a i) := rfl
  refine ⟨P, hCoord, ?_, ?_⟩
  · intro a
    funext i
    simp only [hCoord, hR]
  · intro a
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg R) (norm_nonneg a))).2
    intro i
    rw [hCoord]
    calc
      ‖R (a i)‖ ≤ ‖R‖ * ‖a i‖ := R.le_opNorm (a i)
      _ ≤ ‖R‖ * ‖a‖ :=
        mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) (norm_nonneg R)

private theorem imaginary_insertion_and_restriction
    {H : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∃ (J : (Fin 3 → H) →L[ℝ] (Fin 4 → H))
      (S : (Fin 4 → H) →L[ℝ] (Fin 3 → H)),
      (∀ a, J a = Fin.cases (motive := fun _ : Fin 4 => H) 0 a) ∧
      (∀ y i, S y i = y i.succ) ∧
      (∀ a, S (J a) = a) ∧
      (∀ a, ‖J a‖ = ‖a‖) ∧
      (∀ y, ‖S y‖ ≤ ‖y‖) := by
  let zeroSlot : (Fin 3 → H) →L[ℝ] H := 0
  let J : (Fin 3 → H) →L[ℝ] (Fin 4 → H) :=
    ContinuousLinearMap.pi (Fin.cases zeroSlot (fun i => ContinuousLinearMap.proj i))
  let S : (Fin 4 → H) →L[ℝ] (Fin 3 → H) :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.succ)
  have hZero (a : Fin 3 → H) : J a 0 = 0 := by
    simp only [J, ContinuousLinearMap.pi_apply, Fin.cases_zero, zeroSlot,
      zero_apply]
  have hSucc (a : Fin 3 → H) (i : Fin 3) : J a i.succ = a i := by
    simp only [J, ContinuousLinearMap.pi_apply, Fin.cases_succ, ContinuousLinearMap.proj_apply]
  have hJ (a : Fin 3 → H) : J a = Fin.cases (motive := fun _ : Fin 4 => H) 0 a := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [Fin.cases_zero] using hZero a
    · simpa only [Fin.cases_succ] using hSucc a i
  have hS (y : Fin 4 → H) (i : Fin 3) : S y i = y i.succ := rfl
  have hSJ (a : Fin 3 → H) : S (J a) = a := by
    funext i
    rw [hS, hSucc]
  have hSNorm (y : Fin 4 → H) : ‖S y‖ ≤ ‖y‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2
    intro i
    rw [hS]
    exact norm_le_pi_norm y i.succ
  refine ⟨J, S, hJ, hS, hSJ, ?_, hSNorm⟩
  intro a
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg a)).2
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [hZero, norm_zero]
      exact norm_nonneg a
    · rw [hSucc]
      exact norm_le_pi_norm a i
  · calc
      ‖a‖ = ‖S (J a)‖ := congrArg norm (hSJ a).symm
      _ ≤ ‖J a‖ := hSNorm (J a)

private theorem second_component_derivative
    {X H : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∃ D : (Fin 4 → X × H) →L[ℝ] (Fin 4 → H),
      (∀ x j, D x j = (x j).2) ∧
      (∀ x, ‖D x‖ ≤ ‖x‖) := by
  let D : (Fin 4 → X × H) →L[ℝ] (Fin 4 → H) :=
    ContinuousLinearMap.pi (fun j =>
      (ContinuousLinearMap.snd ℝ X H).comp (ContinuousLinearMap.proj j))
  have hCoord (x : Fin 4 → X × H) (j : Fin 4) : D x j = (x j).2 := rfl
  refine ⟨D, hCoord, ?_⟩
  intro x
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
  intro j
  rw [hCoord]
  calc
    ‖(x j).2‖ ≤ ‖x j‖ := norm_snd_le (x j)
    _ ≤ ‖x‖ := norm_le_pi_norm x j

private theorem signed_right_multiplication
    {X H : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (R₁ : (Fin 4 → X × H) →L[ℝ] (Fin 4 → H) →L[ℝ] (Fin 4 → H)) :
    ∃ B : (Fin 4 → X × H) →L[ℝ] (Fin 4 → H) →L[ℝ] (Fin 4 → H),
      (∀ x, B x = R₁ (fun j => if j = 0 then x j else -x j)) ∧
      (∀ x, ‖B x‖ ≤ ‖R₁‖ * ‖x‖) := by
  let signedProj (j : Fin 4) : (Fin 4 → X × H) →L[ℝ] X × H :=
    if j = 0 then ContinuousLinearMap.proj j else -ContinuousLinearMap.proj j
  let A : (Fin 4 → X × H) →L[ℝ] (Fin 4 → X × H) :=
    ContinuousLinearMap.pi signedProj
  have hA (x : Fin 4 → X × H) (j : Fin 4) :
      A x j = if j = 0 then x j else -x j := by
    change signedProj j x = _
    by_cases h : j = 0
    · simp [signedProj, h]
    · simp [signedProj, h]
  have hANorm (x : Fin 4 → X × H) : ‖A x‖ ≤ ‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
    intro j
    rw [hA]
    split
    · exact norm_le_pi_norm x j
    · rw [norm_neg]
      exact norm_le_pi_norm x j
  let B := R₁.comp A
  refine ⟨B, ?_, ?_⟩
  · intro x
    change R₁ (A x) = _
    exact congrArg R₁ (funext (hA x))
  · intro x
    change ‖R₁ (A x)‖ ≤ _
    calc
      ‖R₁ (A x)‖ ≤ ‖R₁‖ * ‖A x‖ := R₁.le_opNorm (A x)
      _ ≤ ‖R₁‖ * ‖x‖ := mul_le_mul_of_nonneg_left (hANorm x) (norm_nonneg R₁)

private theorem identity_jet_coordinates
    {X H : Type u} [AddCommGroup X] [AddCommGroup H] (e₀ : X) :
    let e := Fin.cases (motive := fun _ : Fin 4 => X × H) (e₀, 0) (fun _ => 0)
    e = Pi.single (0 : Fin 4) (e₀, (0 : H)) ∧
      (fun j => (e j).2) = 0 ∧
      (fun j => if j = 0 then e j else -e j) = e := by
  intro e
  have hZero : e 0 = (e₀, 0) := rfl
  have hSucc (i : Fin 3) : e i.succ = 0 := by
    exact Fin.cases_succ i
  refine ⟨?_, ?_, ?_⟩
  · funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [hZero, Pi.single_eq_same]
    · rw [hSucc, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
  · funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [hZero]
      rfl
    · rw [hSucc]
      rfl
  · funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [ite_eq_left rfl]
    · rw [ite_eq_right (Fin.succ_ne_zero i), hSucc, neg_zero]

theorem the_four_concrete_first_jet_operators_realize_the_neumann_projection_and_signed_right_action :
  ∀ (X H : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H],
    let Y₀ := X × H
    let E := Fin 3 → H
    let V := Fin 4 → H
    let G := Fin 4 → Y₀
    let inj := fun (a : E) => Fin.cases (motive := fun _ : Fin 4 => H) 0 a
    let im := fun (z : V) (i : Fin 3) => z i.succ
    let d := fun (x : G) (j : Fin 4) => (x j).2
    let adj := fun (x : G) (j : Fin 4) => if j = 0 then x j else -x j
    ∀ (e₀ : X) (L : H →L[ℝ] X) (R : H →L[ℝ] H)
      (L₁ R₁ : G →L[ℝ] V →L[ℝ] V) (g : E → G),
      (∀ z, R (R z) = R z) →
      (∀ y, L₁ (Pi.single 0 (e₀,0)) y = y ∧ R₁ (Pi.single 0 (e₀,0)) y = y) →
      g 0 = Fin.cases (motive := fun _ : Fin 4 => Y₀) (e₀,0) (fun _ => 0) →
      ContDiffAt ℝ 1 g 0 →
      (∀ x, fderiv ℝ g 0 x = Fin.cases (motive := fun _ : Fin 4 => Y₀) 0
          (fun i => (L (R (x i)), R (x i)))) →
      let π₀ := fun (a : E) (i : Fin 3) => R (a i)
      let act := fun (x : G) (a : E) => im (R₁ (adj x) (L₁ x (inj a) - d x))
      ∃ (P : E →L[ℝ] E) (J : E →L[ℝ] V) (S : V →L[ℝ] E)
        (D : G →L[ℝ] V) (B : G →L[ℝ] V →L[ℝ] V),
        (∀ a, P a = π₀ a) ∧ (∀ a, J a = inj a) ∧
        (∀ y, S y = im y) ∧ (∀ x, D x = d x) ∧ (∀ x, B x = R₁ (adj x)) ∧
        (∀ a, P (P a) = P a) ∧ (∀ a, S (J a) = a) ∧
        D (g 0) = 0 ∧ (∀ y, L₁ (g 0) y = y) ∧ (∀ y, B (g 0) y = y) ∧
        (∀ x, S (D (fderiv ℝ g 0 x)) = P x) ∧
        (∀ x a, S (B x (L₁ x (J a) - D x)) = act x a) ∧
        (∀ a, act (g 0) a = a) ∧
        (∀ a, ‖P a‖ ≤ ‖R‖ * ‖a‖) ∧
        (∀ a, ‖J a‖ = ‖a‖) ∧ (∀ y, ‖S y‖ ≤ ‖y‖) ∧
        (∀ x, ‖D x‖ ≤ ‖x‖ ∧ ‖B x‖ ≤ ‖R₁‖ * ‖x‖) := by
  intro X H _ _ _ _ _ Y₀ E V G inj im d adj e₀ L R L₁ R₁ g
    hR hMultiply hgZero _hgSmooth hgDerivative π₀ act
  obtain ⟨P, hPCoord, hPIdem, hPNorm⟩ := coordinate_projection R hR
  obtain ⟨J, S, hJ, hSCoord, hSJ, hJNorm, hSNorm⟩ :=
    imaginary_insertion_and_restriction (H := H)
  obtain ⟨D, hDCoord, hDNorm⟩ := second_component_derivative (X := X) (H := H)
  obtain ⟨B, hB, hBNorm⟩ := signed_right_multiplication R₁
  have hP (a : E) : P a = π₀ a := funext (hPCoord a)
  have hS (y : V) : S y = im y := funext (hSCoord y)
  have hD (x : G) : D x = d x := funext (hDCoord x)

  obtain ⟨hSingle, hSecond, hSigned⟩ := identity_jet_coordinates (H := H) e₀
  have hTrueIdentity : g 0 = Pi.single (0 : Fin 4) (e₀, (0 : H)) := hgZero.trans hSingle
  have hDZero : D (g 0) = 0 := by
    rw [hD, hgZero]
    exact hSecond
  have hAdjZero : adj (g 0) = g 0 := by
    rw [hgZero]
    exact hSigned
  have hLeftIdentity (y : V) : L₁ (g 0) y = y := by
    rw [hTrueIdentity]
    exact (hMultiply y).1
  have hRightIdentity (y : V) : B (g 0) y = y := by
    rw [hB]
    change R₁ (adj (g 0)) y = y
    rw [hAdjZero, hTrueIdentity]
    exact (hMultiply y).2

  have hPrincipal (x : E) : S (D (fderiv ℝ g 0 x)) = P x := by
    funext i
    rw [hSCoord, hDCoord, hgDerivative, Fin.cases_succ, hPCoord]
  have hAction (x : G) (a : E) : S (B x (L₁ x (J a) - D x)) = act x a := by
    rw [hS, hB, hJ, hD]
  have hActionIdentity (a : E) : act (g 0) a = a := by
    rw [← hAction, hLeftIdentity, hDZero, sub_zero, hRightIdentity, hSJ]

  exact ⟨P, J, S, D, B, hP, hJ, hS, hD, hB, hPIdem, hSJ,
    hDZero, hLeftIdentity, hRightIdentity, hPrincipal, hAction, hActionIdentity,
    hPNorm, hJNorm, hSNorm, fun x => ⟨hDNorm x, hBNorm x⟩⟩

end KnotHolonomy.ProofExecution20261113.TheThreeComponentCoulombActionRealizesTheBilateralImplicitCorrectionWithItsTrueProjection
