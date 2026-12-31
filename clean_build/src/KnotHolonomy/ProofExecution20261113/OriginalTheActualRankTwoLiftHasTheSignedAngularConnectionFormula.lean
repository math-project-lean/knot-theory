import KnotHolonomy.ProofExecution20261113.OriginalOuterSectionJetsReadTheActualOffAxisCoverTangent
import KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointSectionsActOnTheActualOffAxisRankTwoJets
import KnotHolonomy.ProofExecution20261113.OriginalNormalGaugeConjugatesBothActualAngularDerivatives

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Filter Bundle Manifold
open scoped _root_.Topology ContDiff Manifold Bundle Matrix
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open OriginalOuterSectionJetsReadTheActualOffAxisCoverTangent
open OriginalSmoothAdjointSectionsActOnTheActualOffAxisRankTwoJets
open OriginalNormalGaugeConjugatesBothActualAngularDerivatives

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualRankTwoLiftHasTheSignedAngularConnectionFormula

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
  (C : OrbifoldChart E ν omega)

private def phase (x : Model 4) : Circle :=
  CompatibleCover.normalPhase (ASDGeometry.normalProjection x)

private def turn (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (h : Model 4 → SU2Model) (x : Model 4) : SU2Model :=
  U (phase x) (h x)

private def undo (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (L : Model 4 → SU2Model) (x : Model 4) : SU2Model :=
  (U (phase x)).symm (L x)

/-- The frame identity holds on the whole fiber. In particular it may
be applied to the value of a covariant derivative, independently of any
choice of section representing that value. -/
private theorem frame_apply
    (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hframe : ∀ z : OffAxisSource (G := G) ν C.chart,
      C.unitaryFrame z = (F (coverPoint ν C.chart z)).trans (U (phase z.val)))
    (z : OffAxisSource (G := G) ν C.chart)
    (y : E.Fiber (coverPoint ν C.chart z)) :
    C.unitaryFrame z y = U (phase z.val) (F (coverPoint ν C.chart z) y) := by
  exact congrArg
    (fun T : E.Fiber (coverPoint ν C.chart z) ≃ₗᵢ[ℂ] SU2Model => T y)
    (hframe z)

/-- Both coefficient functions are defined on the full model space.
Their values away from the open source need not agree. -/
private theorem frame_germ
    (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hframe : ∀ z : OffAxisSource (G := G) ν C.chart,
      C.unitaryFrame z = (F (coverPoint ν C.chart z)).trans (U (phase z.val)))
    (s : OriginalSection E) (h : Model 4 → SU2Model)
    (hh : ∀ z : OffAxisSource (G := G) ν C.chart,
      h z.val = F (coverPoint ν C.chart z) (s (coverPoint ν C.chart z)))
    (z : OffAxisSource (G := G) ν C.chart) :
    rankTwoLift E C s =ᶠ[𝓝 z.val] turn U h := by
  filter_upwards [C.offAxis_open.mem_nhds z.property] with x hx
  let p : OffAxisSource (G := G) ν C.chart := ⟨x,hx⟩
  have hr : rankTwoLift E C s p.val =
      C.unitaryFrame p (s (coverPoint ν C.chart p)) := by
    unfold rankTwoLift
    exact dite_eq_left p.property
  change rankTwoLift E C s p.val = U (phase p.val) (h p.val)
  rw [hr,frame_apply E C F U hframe p,hh p]

/-- Pass from a differentiated representative to the actual lift on the
open source. The equality of derivatives is an equality of linear maps. -/
private theorem transfer_on_open
    (O : Set (Model 4)) (hO : IsOpen O)
    (L g : Model 4 → SU2Model)
    (hg : ContDiffOn ℝ ∞ g O)
    (he : ∀ z : O, L =ᶠ[𝓝 z.val] g) :
    ContDiffOn ℝ ∞ L O ∧
    ∀ z : O, L z.val = g z.val ∧ fderiv ℝ L z.val = fderiv ℝ g z.val := by
  constructor
  · intro x hx
    have hs := (hg x hx).contDiffAt (hO.mem_nhds hx)
    exact (hs.congr_of_eventuallyEq (he ⟨x,hx⟩)).contDiffWithinAt
  · intro z
    exact ⟨(he z).self_of_nhds,(he z).fderiv_eq⟩

/-- The negative character contributes the negative angular derivative
to the lift. Moving it to the connection gives the positive correction. -/
private theorem signed_forward
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (D : SU2Model → SU2Model)
    (h L : Model 4 → SU2Model)
    (x v : Model 4) (b y : SU2Model) (a t : ℝ)
    (hL : L x = turn U h x)
    (hdL : fderiv ℝ L x = fderiv ℝ (turn U h) x)
    (hdh : fderiv ℝ h x v = b)
    (hconn : fderiv ℝ h x v + a • D (h x) = y)
    (hd : fderiv ℝ (turn U h) x v =
      U (phase x) (fderiv ℝ h x v) - t • D (turn U h x))
    (hc : fderiv ℝ (turn U h) x v + (a + t) • D (turn U h x) =
      U (phase x) (fderiv ℝ h x v + a • D (h x))) :
    fderiv ℝ L x v = U (phase x) b - t • D (L x) ∧
    fderiv ℝ L x v + (a + t) • D (L x) = U (phase x) y := by
  rw [hdL,hL]
  constructor
  · rw [hd,hdh]
  · rw [hc,hconn]

/-- The inverse character recovers the original coefficient and its jet.
Use the reverse derivative identity on the actual lift itself. -/
private theorem signed_backward
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (D : SU2Model → SU2Model)
    (L : Model 4 → SU2Model)
    (x v : Model 4) (y : SU2Model) (a t : ℝ)
    (hf : fderiv ℝ L x v + (a + t) • D (L x) = U (phase x) y)
    (hb : fderiv ℝ (undo U L) x v + a • D (undo U L x) =
      (U (phase x)).symm (fderiv ℝ L x v + (a + t) • D (L x))) :
    fderiv ℝ (undo U L) x v + a • D (undo U L x) = y := by
  rw [hb,hf]
  exact (U (phase x)).symm_apply_apply y

/-- Differentiate both changes of frame and identify the physical and
orbifold coefficients of exactly the same native connection. -/
theorem theActualRankTwoLiftHasTheSignedAngularConnectionFormula :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
    (C : OrbifoldChart E ν omega),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
      (a : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (A : E.NativeConnection),
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    let D := fun v : SU2Model => Complex.I • ((2 : ℂ) • P₀ v - v)
    (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) →
    (∀ (s : OriginalSection E)
      (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
      (q : ASDGeometry.Complement G),
      F q (A s q (X q)) =
        mvfderiv (𝓡 4) (fun y => F y (s y)) q (X q) +
          a q (X q) • J (F q (s q))) →
    ∀ (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    let θ := fun x : Model 4 =>
      CompatibleCover.normalPhase (ASDGeometry.normalProjection x)
    (∀ z : OffAxisSource (G := G) ν C.chart,
      C.unitaryFrame z = (F (coverPoint ν C.chart z)).trans (U (θ z.val))) →
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      let L := rankTwoLift E C s
      let R := fun x => (U (θ x)).symm (L x)
      ContDiffOn ℝ ∞ L (OffAxisSource (G := G) ν C.chart) ∧
      ContDiffOn ℝ ∞ R (OffAxisSource (G := G) ν C.chart) ∧
      ∀ z : OffAxisSource (G := G) ν C.chart,
        let q := coverPoint ν C.chart z
        L z.val = U (θ z.val) (F q (s q)) ∧ R z.val = F q (s q) ∧
        ∀ v : Model 4,
          let w := coverTangent ν C.chart z v
          let t := (ell : ℝ) * ASDGeometry.angularCoefficient z.val v
          let b := mvfderiv (𝓡 4) (fun y => F y (s y)) q w
          fderiv ℝ L z.val v = U (θ z.val) b - t • D (L z.val) ∧
          fderiv ℝ R z.val v = b ∧
          fderiv ℝ R z.val v + a q w • D (R z.val) =
            (U (θ z.val)).symm
              (fderiv ℝ L z.val v + (a q w + t) • D (L z.val)) ∧
          fderiv ℝ R z.val v + a q w • D (R z.val) = F q (A s q w)) ∧
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ z : OffAxisSource (G := G) ν C.chart,
        let q := coverPoint ν C.chart z
        (∀ w : TangentSpace (𝓡 4) q, A s q w = 0) ↔
        ∀ v : Model 4,
          fderiv ℝ (rankTwoLift E C s) z.val v +
            (a q (coverTangent ν C.chart z v) +
              (ell : ℝ) * ASDGeometry.angularCoefficient z.val v) •
                D (rankTwoLift E C s z.val) = 0) ∧
    ∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ (z : OffAxisSource (G := G) ν C.chart) (v : Model 4),
        fderiv ℝ (rankTwoLift E C s) z.val v +
          (a (coverPoint ν C.chart z) (coverTangent ν C.chart z v) +
            (ell : ℝ) * ASDGeometry.angularCoefficient z.val v) •
              D (rankTwoLift E C s z.val) =
          C.unitaryFrame z (A s (coverPoint ν C.chart z) (coverTangent ν C.chart z v)) := by
  intro K d G E ν omega C F a A J P₀ D hF hA ell U hu hi θ hframe
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let O := OffAxisSource (G := G) ν C.chart
  obtain ⟨_,hnormal,_,hsurj,outer⟩ :=
    outerSectionJetsReadTheActualOffAxisCoverTangent E C F a A hF hA
  obtain ⟨_,_,gauge⟩ :=
    normalGaugeConjugatesBothActualAngularDerivatives ell U hu hi
  have frame := frame_apply E C F U hframe
  have jets : ∀ s : OriginalSection E, SmoothOriginalSection E s →
      let L := rankTwoLift E C s
      let R := undo U L
      ContDiffOn ℝ ∞ L O ∧ ContDiffOn ℝ ∞ R O ∧
      ∀ z : O,
        let q := coverPoint ν C.chart z
        L z.val = U (θ z.val) (F q (s q)) ∧ R z.val = F q (s q) ∧
        ∀ v : Model 4,
          let w := coverTangent ν C.chart z v
          let t := (ell : ℝ) * ASDGeometry.angularCoefficient z.val v
          let b := mvfderiv (𝓡 4) (fun y => F y (s y)) q w
          fderiv ℝ L z.val v = U (θ z.val) b - t • D (L z.val) ∧
          fderiv ℝ R z.val v = b ∧
          fderiv ℝ R z.val v + a q w • D (R z.val) =
            (U (θ z.val)).symm
              (fderiv ℝ L z.val v + (a q w + t) • D (L z.val)) ∧
          fderiv ℝ R z.val v + a q w • D (R z.val) = F q (A s q w) := by
    intro s hs L R
    obtain ⟨h,hh,hread⟩ := outer s hs
    have hval : ∀ z : O, h z.val =
        F (coverPoint ν C.chart z) (s (coverPoint ν C.chart z)) :=
      fun z => (hread z).1
    have germ : ∀ z : O, L =ᶠ[𝓝 z.val] turn U h :=
      frame_germ E C F U hframe s h hval
    obtain ⟨hsmooth,_,hforward⟩ := gauge O h C.offAxis_open hnormal hh
    obtain ⟨hL,hmatch⟩ :=
      transfer_on_open O C.offAxis_open L (turn U h) hsmooth germ
    obtain ⟨_,hR,hreverse⟩ := gauge O L C.offAxis_open hnormal hL
    have hleft (z : O) : L z.val =
        U (θ z.val) (F (coverPoint ν C.chart z) (s (coverPoint ν C.chart z))) := by
      exact (hmatch z).1.trans (congrArg (U (θ z.val)) (hval z))
    have hright (z : O) : R z.val =
        F (coverPoint ν C.chart z) (s (coverPoint ν C.chart z)) := by
      change (U (θ z.val)).symm (L z.val) = _
      rw [hleft z]
      exact (U (θ z.val)).symm_apply_apply _
    refine ⟨hL,hR,?_⟩
    intro z q
    have hnear : ∀ᶠ x in 𝓝 z.val, ∀ hx : x ∈ O,
        let p := coverPoint ν C.chart ⟨x,hx⟩
        R x = F p (s p) :=
      Filter.Eventually.of_forall fun x hx => hright ⟨x,hx⟩
    have hdR : fderiv ℝ R z.val = fderiv ℝ h z.val :=
      ((hread z).2.2.2 R hnear).2.2
    refine ⟨hleft z,hright z,?_⟩
    intro v w t b
    obtain ⟨hdh,hconn⟩ := (hread z).2.1 v
    obtain ⟨hd,_,hc⟩ := hforward z.val z.property v
    obtain ⟨hraw,hforwardA⟩ := signed_forward U D h L z.val v b
      (F q (A s q w)) (a q w) t (hmatch z).1 (hmatch z).2 hdh hconn
      hd (hc (a q w)).1
    have hb := ((hreverse z.val z.property v).2.2 (a q w)).2
    refine ⟨hraw,?_,hb,?_⟩
    · rw [hdR]
      exact hdh
    · exact signed_backward U D L z.val v (F q (A s q w)) (a q w) t
        hforwardA hb
  have formula : ∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ (z : OffAxisSource (G := G) ν C.chart) (v : Model 4),
        fderiv ℝ (rankTwoLift E C s) z.val v +
          (a (coverPoint ν C.chart z) (coverTangent ν C.chart z v) +
            (ell : ℝ) * ASDGeometry.angularCoefficient z.val v) •
              D (rankTwoLift E C s z.val) =
          C.unitaryFrame z (A s (coverPoint ν C.chart z) (coverTangent ν C.chart z v)) := by
    intro s hs z v
    let q := coverPoint ν C.chart z
    let w := coverTangent ν C.chart z v
    have hv := ((jets s hs).2.2 z).2.2 v
    have hundo := hv.2.2.1.symm.trans hv.2.2.2
    let t := (ell : ℝ) * ASDGeometry.angularCoefficient z.val v
    let L := rankTwoLift E C s
    calc
      fderiv ℝ L z.val v + (a q w + t) • D (L z.val) =
          U (θ z.val) (F q (A s q w)) := by
        apply (U (θ z.val)).symm.injective
        exact hundo.trans ((U (θ z.val)).symm_apply_apply (F q (A s q w))).symm
      _ = C.unitaryFrame z (A s q w) := (frame z (A s q w)).symm
  refine ⟨jets,?_,formula⟩
  -- Surjectivity is essential in the reverse implication, where the
  -- prescribed vector lives in the physical tangent space.
  intro s hs z q
  constructor
  · intro hzero v
    calc
      _ = C.unitaryFrame z (A s q (coverTangent ν C.chart z v)) :=
        formula s hs z v
      _ = C.unitaryFrame z 0 :=
        congrArg (C.unitaryFrame z) (hzero (coverTangent ν C.chart z v))
      _ = 0 := map_zero (C.unitaryFrame z)
  · intro hzero w
    obtain ⟨v,hv⟩ := hsurj z w
    have hread := (formula s hs z v).symm.trans (hzero v)
    apply (C.unitaryFrame z).injective
    rw [map_zero,← hv]
    exact hread

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omega : ℝ}
    (C : OrbifoldChart E ν omega),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model)
      (a : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (A : E.NativeConnection),
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    let D := fun v : SU2Model => Complex.I • ((2 : ℂ) • P₀ v - v)
    (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) →
    (∀ (s : OriginalSection E)
      (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
      (q : ASDGeometry.Complement G),
      F q (A s q (X q)) =
        mvfderiv (𝓡 4) (fun y => F y (s y)) q (X q) +
          a q (X q) • J (F q (s q))) →
    ∀ (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    let θ := fun x : Model 4 =>
      CompatibleCover.normalPhase (ASDGeometry.normalProjection x)
    (∀ z : OffAxisSource (G := G) ν C.chart,
      C.unitaryFrame z = (F (coverPoint ν C.chart z)).trans (U (θ z.val))) →
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      let L := rankTwoLift E C s
      let R := fun x => (U (θ x)).symm (L x)
      ContDiffOn ℝ ∞ L (OffAxisSource (G := G) ν C.chart) ∧
      ContDiffOn ℝ ∞ R (OffAxisSource (G := G) ν C.chart) ∧
      ∀ z : OffAxisSource (G := G) ν C.chart,
        let q := coverPoint ν C.chart z
        L z.val = U (θ z.val) (F q (s q)) ∧ R z.val = F q (s q) ∧
        ∀ v : Model 4,
          let w := coverTangent ν C.chart z v
          let t := (ell : ℝ) * ASDGeometry.angularCoefficient z.val v
          let b := mvfderiv (𝓡 4) (fun y => F y (s y)) q w
          fderiv ℝ L z.val v = U (θ z.val) b - t • D (L z.val) ∧
          fderiv ℝ R z.val v = b ∧
          fderiv ℝ R z.val v + a q w • D (R z.val) =
            (U (θ z.val)).symm
              (fderiv ℝ L z.val v + (a q w + t) • D (L z.val)) ∧
          fderiv ℝ R z.val v + a q w • D (R z.val) = F q (A s q w)) ∧
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ z : OffAxisSource (G := G) ν C.chart,
        let q := coverPoint ν C.chart z
        (∀ w : TangentSpace (𝓡 4) q, A s q w = 0) ↔
        ∀ v : Model 4,
          fderiv ℝ (rankTwoLift E C s) z.val v +
            (a q (coverTangent ν C.chart z v) +
              (ell : ℝ) * ASDGeometry.angularCoefficient z.val v) •
                D (rankTwoLift E C s z.val) = 0) ∧
    ∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ (z : OffAxisSource (G := G) ν C.chart) (v : Model 4),
        fderiv ℝ (rankTwoLift E C s) z.val v +
          (a (coverPoint ν C.chart z) (coverTangent ν C.chart z v) +
            (ell : ℝ) * ASDGeometry.angularCoefficient z.val v) •
              D (rankTwoLift E C s z.val) =
          C.unitaryFrame z (A s (coverPoint ν C.chart z) (coverTangent ν C.chart z v)) := theActualRankTwoLiftHasTheSignedAngularConnectionFormula.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheActualRankTwoLiftHasTheSignedAngularConnectionFormula
