import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointSectionsActOnTheActualOffAxisRankTwoJets

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
open Set Filter Bundle Manifold
open scoped _root_.Topology ContDiff Manifold Bundle
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open OriginalSmoothAdjointSectionsActOnTheActualOffAxisRankTwoJets

namespace KnotHolonomy.ProofExecution20261113.OriginalRankTwoCoverCoefficientsGiveTheActualNativeAdjointCondition

universe u

/-- Evaluate the coefficient on one vector and cancel the derivative
of the test section.  The coefficient on the rank-two model only has
to be real linear. -/
private theorem commutator_on_a_first_jet
    (t dt : AdjointModel)
    (B : AdjointModel →L[ℝ] AdjointModel) (H : SU2Model →L[ℝ] SU2Model)
    (w dw tw dtw : SU2Model)
    (hB : ∀ (a : AdjointModel) (u : SU2Model),
      AdjointFiber.toEnd SU2Model (B a) u =
        H (AdjointFiber.toEnd SU2Model a u) - AdjointFiber.toEnd SU2Model a (H u))
    (htw : tw = AdjointFiber.toEnd SU2Model t w)
    (hdtw : dtw = AdjointFiber.toEnd SU2Model dt w +
      AdjointFiber.toEnd SU2Model t dw) :
    AdjointFiber.toEnd SU2Model (dt + B t) w =
      (dtw + H tw) - AdjointFiber.toEnd SU2Model t (dw + H w) := by
  change AdjointFiber.toEnd SU2Model dt w + AdjointFiber.toEnd SU2Model (B t) w =
    (dtw + H tw) - AdjointFiber.toEnd SU2Model t (dw + H w)
  rw [hB t w, htw, hdtw, map_add]
  abel

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
  {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
  (A : E.NativeConnection) (Dref : NativeAdjointConnection E J A)

/-- Transport the defining property of the native derivative to exactly
the point and tangent used in the orbifold contract.  No choice of a
local inverse for the base covering occurs in this identity. -/
private theorem native_derivative_in_frame
    (T : Section E) (hT : SmoothSection E J T)
    (s : OriginalSection E) (hs : SmoothOriginalSection E s)
    (z : OffAxisSource (G := G) ν C.chart) (v : Model 4)
    (hσ : rankTwoLift E C s z.val = C.unitaryFrame z (s (coverPoint ν C.chart z)))
    (ht : ∀ w : E.Fiber (coverPoint ν C.chart z),
      AdjointFiber.toEnd SU2Model (localLift E C T z.val) (C.unitaryFrame z w) =
        C.unitaryFrame z (AdjointFiber.toEnd _ (T (coverPoint ν C.chart z)) w))
    (hframe : ∀ (t : Fiber E (coverPoint ν C.chart z))
        (w : E.Fiber (coverPoint ν C.chart z)),
      AdjointFiber.toEnd SU2Model (C.fiberIsometry z t) (C.unitaryFrame z w) =
        C.unitaryFrame z (AdjointFiber.toEnd _ t w)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let q := coverPoint ν C.chart z
    let ξ := coverTangent ν C.chart z v
    AdjointFiber.toEnd SU2Model (C.fiberIsometry z (Dref.val T q ξ))
        (rankTwoLift E C s z.val) =
      C.unitaryFrame z (A (fun p => AdjointFiber.toEnd _ (T p) (s p)) q ξ) -
        AdjointFiber.toEnd SU2Model (localLift E C T z.val)
          (C.unitaryFrame z (A s q ξ)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let q := coverPoint ν C.chart z
  let ξ := coverTangent ν C.chart z v
  have hD := Dref.property.2 T s hT hs q ξ
  have hsub :
      AdjointFiber.toEnd _ (Dref.val T q ξ) (s q) =
        A (fun p => AdjointFiber.toEnd _ (T p) (s p)) q ξ -
          AdjointFiber.toEnd _ (T q) (A s q ξ) := hD
  change AdjointFiber.toEnd SU2Model (C.fiberIsometry z (Dref.val T q ξ))
      (rankTwoLift E C s z.val) =
    C.unitaryFrame z (A (fun p => AdjointFiber.toEnd _ (T p) (s p)) q ξ) -
      AdjointFiber.toEnd SU2Model (localLift E C T z.val)
        (C.unitaryFrame z (A s q ξ))
  calc
    _ = AdjointFiber.toEnd SU2Model (C.fiberIsometry z (Dref.val T q ξ))
          (C.unitaryFrame z (s q)) := by rw [hσ]
    _ = C.unitaryFrame z (AdjointFiber.toEnd _ (Dref.val T q ξ) (s q)) :=
      hframe (Dref.val T q ξ) (s q)
    _ = C.unitaryFrame z
          (A (fun p => AdjointFiber.toEnd _ (T p) (s p)) q ξ -
            AdjointFiber.toEnd _ (T q) (A s q ξ)) := congrArg (C.unitaryFrame z) hsub
    _ = C.unitaryFrame z (A (fun p => AdjointFiber.toEnd _ (T p) (s p)) q ξ) -
          C.unitaryFrame z (AdjointFiber.toEnd _ (T q) (A s q ξ)) :=
      (C.unitaryFrame z).map_sub _ _
    _ = _ := by rw [ht (A s q ξ)]

/-- Apply the two given rank-two equations to the test and its image.
The first derivative of the adjoint lift is the within derivative on
the open off-axis set, as in the final cover condition. -/
private theorem coefficient_on_lifted_test
    (T : Section E) (s : OriginalSection E)
    (σ ρ : Model 4 → SU2Model)
    (z : OffAxisSource (G := G) ν C.chart) (v : Model 4)
    (B : AdjointModel →L[ℝ] AdjointModel) (H : SU2Model →L[ℝ] SU2Model)
    (hB : ∀ (a : AdjointModel) (u : SU2Model),
      AdjointFiber.toEnd SU2Model (B a) u =
        H (AdjointFiber.toEnd SU2Model a u) - AdjointFiber.toEnd SU2Model a (H u))
    (hval : ρ z.val =
      AdjointFiber.toEnd SU2Model (localLift E C T z.val) (σ z.val))
    (hder :
      fderiv ℝ ρ z.val v =
        AdjointFiber.toEnd SU2Model
          (fderivWithin ℝ (localLift E C T) (OffAxisSource (G := G) ν C.chart) z.val v)
          (σ z.val) +
        AdjointFiber.toEnd SU2Model (localLift E C T z.val)
          (fderiv ℝ σ z.val v)) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let q := coverPoint ν C.chart z
    let ξ := coverTangent ν C.chart z v
    let τ : OriginalSection E := fun p => AdjointFiber.toEnd _ (T p) (s p)
    fderiv ℝ σ z.val v + H (σ z.val) =
      C.unitaryFrame z (A s q ξ) →
    fderiv ℝ ρ z.val v + H (ρ z.val) =
      C.unitaryFrame z (A τ q ξ) →
    AdjointFiber.toEnd SU2Model
        (fderivWithin ℝ (localLift E C T) (OffAxisSource (G := G) ν C.chart) z.val v +
          B (localLift E C T z.val))
        (σ z.val) =
      C.unitaryFrame z (A τ q ξ) -
        AdjointFiber.toEnd SU2Model (localLift E C T z.val)
          (C.unitaryFrame z (A s q ξ)) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let q := coverPoint ν C.chart z
  let ξ := coverTangent ν C.chart z v
  let τ : OriginalSection E := fun p => AdjointFiber.toEnd _ (T p) (s p)
  change fderiv ℝ σ z.val v + H (σ z.val) = C.unitaryFrame z (A s q ξ) →
    fderiv ℝ ρ z.val v + H (ρ z.val) = C.unitaryFrame z (A τ q ξ) →
    AdjointFiber.toEnd SU2Model
        (fderivWithin ℝ (localLift E C T) (OffAxisSource (G := G) ν C.chart) z.val v +
          B (localLift E C T z.val))
        (σ z.val) =
      C.unitaryFrame z (A τ q ξ) -
        AdjointFiber.toEnd SU2Model (localLift E C T z.val)
          (C.unitaryFrame z (A s q ξ))
  intro hs hτ
  have h := commutator_on_a_first_jet
    (localLift E C T z.val)
    (fderivWithin ℝ (localLift E C T) (OffAxisSource (G := G) ν C.chart) z.val v)
    B H (σ z.val) (fderiv ℝ σ z.val v)
    (ρ z.val) (fderiv ℝ ρ z.val v)
    hB hval hder
  rw [hs,hτ] at h
  exact h

/-- Local representatives can depend on the test, point and direction.
This form lets an explicit gauge computation use its own extensions of
both test sections when applying the product rule. -/
private theorem condition_of_local_representatives :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
    (A : E.NativeConnection) (Dref : NativeAdjointConnection E J A)
    (B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel)
    (H : Model 4 → Model 4 → SU2Model →L[ℝ] SU2Model),
    ContDiffOn ℝ ∞ B (ASDGeometry.uniformizingSource G ν C.chart) →
    (∀ z ∈ ASDGeometry.uniformizingSource G ν C.chart,
      ∀ (v : Model 4) (a b : AdjointModel),
        inner ℝ (B z v a) b + inner ℝ a (B z v b) = 0) →
    (∀ (z : OffAxisSource (G := G) ν C.chart)
        (v : Model 4) (t : AdjointModel) (u : SU2Model),
      AdjointFiber.toEnd SU2Model (B z.val v t) u =
        H z.val v (AdjointFiber.toEnd SU2Model t u) -
          AdjointFiber.toEnd SU2Model t (H z.val v u)) →
    (letI := G.ambientCharts
     letI := G.ambientManifold
     ∀ s : OriginalSection E, SmoothOriginalSection E s →
       ∀ (z : OffAxisSource (G := G) ν C.chart) (v : Model 4),
         ∃ σ : Model 4 → SU2Model,
           (∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
             σ x = C.unitaryFrame ⟨x,hx⟩ (s (coverPoint ν C.chart ⟨x,hx⟩))) ∧
           fderiv ℝ σ z.val v + H z.val v (σ z.val) =
           C.unitaryFrame z (A s (coverPoint ν C.chart z) (coverTangent ν C.chart z v))) →
    CoverConnectionCondition E C J A Dref B := by
  intro K d G E J ν omega C A Dref B H hB hskew hcomm hA
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  refine ⟨hB,hskew,?_⟩
  intro T hT z v
  obtain ⟨_,htests,hcanonical,hact,hframe,hext⟩ :=
    smooth_adjoint_sections_act_on_the_actual_off_axis_rank_two_jets E J C T hT
  apply hext z
  intro s hs
  let τ : OriginalSection E := fun q => AdjointFiber.toEnd _ (T q) (s q)
  obtain ⟨hτ,_,hjet⟩ := htests s hs
  obtain ⟨σ,hσ,hAσ⟩ := hA s hs z v
  obtain ⟨ρ,hρ,hAρ⟩ := hA τ hτ z v
  obtain ⟨_,_,hv,hval,hder⟩ := hjet z σ ρ hσ hρ
  have hw : rankTwoLift E C s z.val = σ z.val :=
    (hcanonical s hs z).1.trans hv.symm
  have hleft := coefficient_on_lifted_test E C A T s σ ρ z v (B z.val v) (H z.val v)
    (hcomm z v) hval (hder v) hAσ hAρ
  have hright := native_derivative_in_frame E J C A Dref T hT s hs z v
    (hw.trans hv) (hact z) (hframe z)
  rw [← hw] at hleft
  exact hleft.trans hright.symm

/-- Assemble chartwise witnesses in the order required by the reference
construction. Neither the rank-two model coefficient nor a choice of
representatives has to be made uniformly over the atlas. The chosen B
is retained for each chart, together with the original native derivative. -/
private theorem atlas_condition_of_local_rank_two_equations
    (L : OrbifoldAtlas E ν omega)
    (hcharts : ∀ i : Completion.Surface d,
      let C := L.charts i
      ∃ (B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel)
        (H : Model 4 → Model 4 → SU2Model →L[ℝ] SU2Model),
        ContDiffOn ℝ ∞ B (ASDGeometry.uniformizingSource G ν C.chart) ∧
        (∀ z ∈ ASDGeometry.uniformizingSource G ν C.chart,
          ∀ (v : Model 4) (a b : AdjointModel),
            inner ℝ (B z v a) b + inner ℝ a (B z v b) = 0) ∧
        (∀ (z : OffAxisSource (G := G) ν C.chart)
            (v : Model 4) (t : AdjointModel) (u : SU2Model),
          AdjointFiber.toEnd SU2Model (B z.val v t) u =
            H z.val v (AdjointFiber.toEnd SU2Model t u) -
              AdjointFiber.toEnd SU2Model t (H z.val v u)) ∧
        (letI := G.ambientCharts
         letI := G.ambientManifold
         ∀ s : OriginalSection E, SmoothOriginalSection E s →
           ∀ (z : OffAxisSource (G := G) ν C.chart) (v : Model 4),
             ∃ σ : Model 4 → SU2Model,
               (∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
                 σ x = C.unitaryFrame ⟨x,hx⟩ (s (coverPoint ν C.chart ⟨x,hx⟩))) ∧
               fderiv ℝ σ z.val v + H z.val v (σ z.val) =
                 C.unitaryFrame z
                   (A s (coverPoint ν C.chart z) (coverTangent ν C.chart z v)))) :
    (∀ i : Completion.Surface d,
      ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
        CoverConnectionCondition E (L.charts i) J A Dref B) ∧
    OrbifoldConnectionGoal E ν omega J A Dref := by
  have hlocal : ∀ i : Completion.Surface d,
      ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
        CoverConnectionCondition E (L.charts i) J A Dref B := by
    intro i
    obtain ⟨B,H,hB,hskew,hcomm,hA⟩ := hcharts i
    exact ⟨B,condition_of_local_representatives E J (L.charts i) A Dref B H
      hB hskew hcomm hA⟩
  exact ⟨hlocal,L,hlocal⟩

/-- The coefficient may be specified by any rank-two connection formula
on the off-axis source. Only the resulting adjoint coefficient has to
extend smoothly and skew-adjointly to the full source. -/
theorem rank_two_cover_coefficients_give_the_actual_native_adjoint_condition :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
    (A : E.NativeConnection) (Dref : NativeAdjointConnection E J A)
    (B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel)
    (H : Model 4 → Model 4 → SU2Model →L[ℝ] SU2Model),
    ContDiffOn ℝ ∞ B (ASDGeometry.uniformizingSource G ν C.chart) →
    (∀ z ∈ ASDGeometry.uniformizingSource G ν C.chart,
      ∀ (v : Model 4) (a b : AdjointModel),
        inner ℝ (B z v a) b + inner ℝ a (B z v b) = 0) →
    (∀ (z : OffAxisSource (G := G) ν C.chart)
        (v : Model 4) (t : AdjointModel) (u : SU2Model),
      AdjointFiber.toEnd SU2Model (B z.val v t) u =
        H z.val v (AdjointFiber.toEnd SU2Model t u) -
          AdjointFiber.toEnd SU2Model t (H z.val v u)) →
    (letI := G.ambientCharts
     letI := G.ambientManifold
     ∀ s : OriginalSection E, SmoothOriginalSection E s →
       ∀ (z : OffAxisSource (G := G) ν C.chart) (v : Model 4),
         fderiv ℝ (rankTwoLift E C s) z.val v +
             H z.val v (rankTwoLift E C s z.val) =
           C.unitaryFrame z (A s (coverPoint ν C.chart z) (coverTangent ν C.chart z v))) →
    CoverConnectionCondition E C J A Dref B := by
  intro K d G E J ν omega C A Dref B H hB hskew hcomm hA
  apply condition_of_local_representatives E J C A Dref B H hB hskew hcomm
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  change ∀ s : OriginalSection E, SmoothOriginalSection E s →
    ∀ (z : OffAxisSource (G := G) ν C.chart) (v : Model 4),
      ∃ σ : Model 4 → SU2Model,
        (∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ OffAxisSource (G := G) ν C.chart,
          σ x = C.unitaryFrame ⟨x,hx⟩ (s (coverPoint ν C.chart ⟨x,hx⟩))) ∧
        fderiv ℝ σ z.val v + H z.val v (σ z.val) =
          C.unitaryFrame z (A s (coverPoint ν C.chart z) (coverTangent ν C.chart z v))
  intro s hs z v
  refine ⟨rankTwoLift E C s,?_,hA s hs z v⟩
  apply Eventually.of_forall
  intro x hx
  unfold rankTwoLift
  exact dite_eq_left hx

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (J : Geometry E)
    {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
    (A : E.NativeConnection) (Dref : NativeAdjointConnection E J A)
    (B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel)
    (H : Model 4 → Model 4 → SU2Model →L[ℝ] SU2Model),
    ContDiffOn ℝ ∞ B (ASDGeometry.uniformizingSource G ν C.chart) →
    (∀ z ∈ ASDGeometry.uniformizingSource G ν C.chart,
      ∀ (v : Model 4) (a b : AdjointModel),
        inner ℝ (B z v a) b + inner ℝ a (B z v b) = 0) →
    (∀ (z : OffAxisSource (G := G) ν C.chart)
        (v : Model 4) (t : AdjointModel) (u : SU2Model),
      AdjointFiber.toEnd SU2Model (B z.val v t) u =
        H z.val v (AdjointFiber.toEnd SU2Model t u) -
          AdjointFiber.toEnd SU2Model t (H z.val v u)) →
    (letI := G.ambientCharts
     letI := G.ambientManifold
     ∀ s : OriginalSection E, SmoothOriginalSection E s →
       ∀ (z : OffAxisSource (G := G) ν C.chart) (v : Model 4),
         fderiv ℝ (rankTwoLift E C s) z.val v +
             H z.val v (rankTwoLift E C s z.val) =
           C.unitaryFrame z (A s (coverPoint ν C.chart z) (coverTangent ν C.chart z v))) →
    CoverConnectionCondition E C J A Dref B := rank_two_cover_coefficients_give_the_actual_native_adjoint_condition.{u}

end KnotHolonomy.ProofExecution20261113.OriginalRankTwoCoverCoefficientsGiveTheActualNativeAdjointCondition
