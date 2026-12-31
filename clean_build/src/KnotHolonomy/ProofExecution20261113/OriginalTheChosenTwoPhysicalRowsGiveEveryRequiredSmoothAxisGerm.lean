import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalAxisEquationsSupplyAllTheStrongAffineRows
import KnotHolonomy.ProofExecution20261113.OriginalTheSameStrongAffineEquationDeterminesTheSmoothAxisGerm

noncomputable section
open Set Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDRegularSourcePRO002NativeBodyFullRankRead
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (Twelve)
open OriginalASDRegularSourcePRO002HigherFullAxisSignedPrincipal (signedPrincipal)
open OriginalTheSamePhysicalAxisEquationsSupplyAllTheStrongAffineRows
open OriginalTheSameStrongAffineEquationDeterminesTheSmoothAxisGerm
open private actual_off_axis_source_iff from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms
open scoped Topology ContDiff Manifold BigOperators Matrix Matrix.Norms.Elementwise Classical

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 8100

local notation "V" => Model 4

namespace KnotHolonomy.ProofExecution20261113.OriginalTheChosenTwoPhysicalRowsGiveEveryRequiredSmoothAxisGerm

universe u

/- The equivalence with the deleted affine axis is local to a window
whose image lies in the uniformizing source. -/
private theorem punctured_window
    (coord : V → V) (U Off W : Set V)
    (hOff : ∀ z, z ∈ Off ↔ z ∈ U ∧ ASDGeometry.normalProjection z ≠ 0)
    (hsub : ∀ x ∈ W, coord x ∈ U) :
    W \ {x | ASDGeometry.normalProjection (coord x) = 0} = W ∩ coord ⁻¹' Off := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, (hOff (coord x)).mpr ⟨hsub x hx.1, hx.2⟩⟩
  · intro hx
    exact ⟨hx.1, ((hOff (coord x)).mp hx.2).2⟩

/- Keep the same read, sign and all three coefficient fields when
passing to the punctured equation. The representative is identified
pointwise only on the off-axis part of the smaller ball. -/
private theorem remove_axis_for_read
    (c : V) (hc : ASDGeometry.normalProjection c = 0) (L : V ≃L[ℝ] V)
    (U Off W : Set V)
    (hOff : ∀ z, z ∈ Off ↔ z ∈ U ∧ ASDGeometry.normalProjection z ≠ 0)
    (hsub : ∀ x ∈ W, c + L x ∈ U)
    (hW : IsOpen W) (hz : (0 : V) ∈ W)
    (ϵ : ℝ) (hϵ : ϵ = 1 ∨ ϵ = -1)
    (P : V → Fin 4 → Twelve →L[ℝ] Twelve)
    (D : V → Twelve →L[ℝ] Twelve) (F u : V → Twelve)
    (hP0 : ∀ i, P 0 i = signedPrincipal 1 ϵ i)
    (hP : ∀ i, ContDiffOn ℝ ∞ (fun x => P x i) W)
    (hD : ContDiffOn ℝ ∞ D W) (hF : ContDiffOn ℝ ∞ F W)
    (hmem : MemLp u 2 ((volume : Measure V).restrict W))
    (hsmooth : ContDiffOn ℝ ∞ u ((fun x => c + L x) ⁻¹' Off))
    (hrow : ∀ x ∈ W, c + L x ∈ Off →
      (∑ i, P x i (fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i))) +
        D x (u x) = F x) :
    ∃ t > 0, let O := Metric.ball (0 : V) t
             ∃ f : V → Twelve, ContDiffOn ℝ ∞ f O ∧
               Set.EqOn f u (O ∩ (fun x => c + L x) ⁻¹' Off) := by
  let coord := fun x : V => c + L x
  let axis := {x : V | ASDGeometry.normalProjection (coord x) = 0}
  have hpunct : W \ axis = W ∩ coord ⁻¹' Off :=
    punctured_window coord U Off W hOff hsub
  have hreg : ContDiffOn ℝ ∞ u (W \ axis) := by
    rw [hpunct]
    exact hsmooth.mono Set.inter_subset_right
  have heq : ∀ x ∈ W \ axis,
      (∑ i, P x i (fderiv ℝ u x (EuclideanSpace.basisFun (Fin 4) ℝ i))) +
        D x (u x) = F x := by
    rw [hpunct]
    exact fun x hx => hrow x hx.1 hx.2
  obtain ⟨t, ht, hsmall⟩ :=
    the_same_strong_affine_equation_determines_the_smooth_axis_germ
      ϵ hϵ W hW hz P D F hP0 hP hD hF c L u hc hmem hreg heq
  extract_lets O at hsmall
  obtain ⟨hOW, f, _, hf, he⟩ := hsmall
  have hO : O \ axis = O ∩ coord ⁻¹' Off :=
    punctured_window coord U Off O hOff (fun x hx => hsub x (hOW hx))
  refine ⟨t, ht, f, hf, ?_⟩
  change Set.EqOn f u (O ∩ coord ⁻¹' Off)
  rw [← hO]
  exact he

theorem the_chosen_two_physical_rows_give_every_required_smooth_axis_germ :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk) (_hP : Nonempty (ASDGeometry.Complement S.completion))
      (_hν : 0 < ν),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion ν C.chart
    let Off := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    let g := S.metricData.metric
    let M := ASDGeometry.Complement S.completion
    ∀ (j : ∀ q : M, ASDAdjoint.Fiber S.bundle q)
      (γ : ∀ q : M, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ q : M,
        let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q;
        -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
          CovariantSobolev.metricFrame g q i]) = 0) →
      (∀ q : M,
        let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q
        ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
          a + ASDGeometry.hodgeAt S.completion g q a = 0 ∧
          ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q = a ![u,v] • j q) →
    ∀ (Z : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ASDAdjoint.AdjointModel),
      ContDiffOn ℝ ∞ Z U →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
        let q := ASDAdjoint.coverPoint ν C.chart z
        let d := ASDAdjoint.coverTangent ν C.chart z
        ∀ v w : V, Z z.val ![v,w] =
          -((γ q + ASDGeometry.hodgeAt S.completion g q (γ q)) ![d v,d w]) •
            C.fiberIsometry z (j q)) →
      let θ := actualOriginalNativeTensorRawCoverRead S.bundle C 1 T
      ∀ c ∈ U, ASDGeometry.normalProjection c = 0 →
      ∀ R : ℝ, 0 < R → Metric.closedBall c R ⊆ U →
      (∀ L : V ≃L[ℝ] V,
        let coord := fun x : V => c + L x
        let u := fun x : V => tensorBodyRead
          ((θ (coord x)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
        MemLp u 2 ((volume : Measure V).restrict (coord ⁻¹' Metric.ball c R)) ∧
        ContDiffOn ℝ ∞ u (coord ⁻¹' Off)) →
      ∃ (L : V ≃L[ℝ] V) (t : ℝ), 0 < t ∧
        let coord := fun x : V => c + L x
        let O := Metric.ball (0 : V) t
        let u := fun x : V => tensorBodyRead
          ((θ (coord x)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
        ∃ f : V → Twelve, ContDiffOn ℝ ∞ f O ∧ Set.EqOn f u (O ∩ coord ⁻¹' Off) := by
  intro K disk ν omega S hGeom s hP hν
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro C U Off T hT g M j γ hdiag hcurl Z hZ hsource θ c _hcU hc R hR hBall hreads
  have hinside : Metric.ball c R ⊆ U := Metric.ball_subset_closedBall.trans hBall
  obtain ⟨L, ϵ, P, D, F, hdata⟩ :=
    the_same_physical_axis_equations_supply_all_the_strong_affine_rows
      S hGeom s hP hν c hc R hR hinside Z hZ T hT j γ hdiag hcurl hsource
  extract_lets coord W e theta pull read at hdata
  obtain ⟨hW, hz, hϵ, hP0, hPs, hD, hF, hrow⟩ := hdata
  obtain ⟨hmem, hreg⟩ := hreads L
  have hoff : ∀ z, z ∈ Off ↔ z ∈ U ∧ ASDGeometry.normalProjection z ≠ 0 :=
    actual_off_axis_source_iff (ν := ν) C.chart
  have hsub : ∀ x ∈ W, c + L x ∈ U := fun _ hx => hinside hx
  refine ⟨L, ?_⟩
  exact remove_axis_for_read c hc L U Off W hoff hsub hW hz ϵ hϵ P D F read
    hP0 hPs hD hF hmem hreg hrow

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions)
      (s : Completion.Surface disk) (_hP : Nonempty (ASDGeometry.Complement S.completion))
      (_hν : 0 < ν),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    let C := S.atlas.charts s
    let U := ASDGeometry.uniformizingSource S.completion ν C.chart
    let Off := ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart
    ∀ (T : ASDAdjoint.CovariantTensor S.bundle 1),
      CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T →
    let g := S.metricData.metric
    let M := ASDGeometry.Complement S.completion
    ∀ (j : ∀ q : M, ASDAdjoint.Fiber S.bundle q)
      (γ : ∀ q : M, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ q : M,
        let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q;
        -(∑ i : Fin 4, J ![CovariantSobolev.metricFrame g q i,
          CovariantSobolev.metricFrame g q i]) = 0) →
      (∀ q : M,
        let J := CovariantSobolev.jetAt ASDAdjoint.AdjointModel g S.nativeAdjoint.val T 1 q
        ∃ a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
          a + ASDGeometry.hodgeAt S.completion g q a = 0 ∧
          ∀ u v, J ![u,v] - J ![v,u] + γ q ![u,v] • j q = a ![u,v] • j q) →
    ∀ (Z : V → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => V) ASDAdjoint.AdjointModel),
      ContDiffOn ℝ ∞ Z U →
      (∀ z : ASDAdjoint.OffAxisSource (G := S.completion) ν C.chart,
        let q := ASDAdjoint.coverPoint ν C.chart z
        let d := ASDAdjoint.coverTangent ν C.chart z
        ∀ v w : V, Z z.val ![v,w] =
          -((γ q + ASDGeometry.hodgeAt S.completion g q (γ q)) ![d v,d w]) •
            C.fiberIsometry z (j q)) →
      let θ := actualOriginalNativeTensorRawCoverRead S.bundle C 1 T
      ∀ c ∈ U, ASDGeometry.normalProjection c = 0 →
      ∀ R : ℝ, 0 < R → Metric.closedBall c R ⊆ U →
      (∀ L : V ≃L[ℝ] V,
        let coord := fun x : V => c + L x
        let u := fun x : V => tensorBodyRead
          ((θ (coord x)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
        MemLp u 2 ((volume : Measure V).restrict (coord ⁻¹' Metric.ball c R)) ∧
        ContDiffOn ℝ ∞ u (coord ⁻¹' Off)) →
      ∃ (L : V ≃L[ℝ] V) (t : ℝ), 0 < t ∧
        let coord := fun x : V => c + L x
        let O := Metric.ball (0 : V) t
        let u := fun x : V => tensorBodyRead
          ((θ (coord x)).compContinuousLinearMap (fun _ : Fin 1 => L.toContinuousLinearMap))
        ∃ f : V → Twelve, ContDiffOn ℝ ∞ f O ∧ Set.EqOn f u (O ∩ coord ⁻¹' Off) := the_chosen_two_physical_rows_give_every_required_smooth_axis_germ.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheChosenTwoPhysicalRowsGiveEveryRequiredSmoothAxisGerm
