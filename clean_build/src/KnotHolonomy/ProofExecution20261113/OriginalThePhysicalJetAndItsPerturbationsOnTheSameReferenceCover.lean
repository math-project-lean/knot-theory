import KnotHolonomy.ProofExecution20261113.OriginalTheActualRankTwoLiftHasTheSignedAngularConnectionFormula
import KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedReferenceJetGivesTheNativeCoverConnection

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
open scoped _root_.Topology Bundle Manifold ContDiff
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDGeometry
open ASDAdjoint (OffAxisSource coverPoint coverTangent)
open scoped Matrix InnerProductSpace
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.ASDAdjoint
open KnotHolonomy.ProofExecution20261113.OriginalSmoothAdjointSectionsActOnTheActualOffAxisRankTwoJets
open KnotHolonomy.ProofExecution20261113
open OriginalTheActualRankTwoLiftHasTheSignedAngularConnectionFormula
open OriginalTheCorrectedReferenceJetGivesTheNativeCoverConnection

namespace KnotHolonomy.ProofExecution20261113.OriginalThePhysicalJetAndItsPerturbationsOnTheSameReferenceCover

universe u

/-- The increment of the scalar coefficient in the lifted equation
acts on the actual value of the lift. This comparison does not require
that the lift be nonzero. -/
private theorem perturbationReadout :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omegaReal : ℝ} (C : OrbifoldChart E ν omegaReal)
    (A₀ : E.NativeConnection),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ∀ q : Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (ell : ℕ),
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    let D := fun v : SU2Model => Complex.I • ((2 : ℂ) • P₀ v - v)
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ (z : OffAxisSource (G := G) ν C.chart) (v : Model 4),
        fderiv ℝ (rankTwoLift E C s) z.val v +
          (a (coverPoint ν C.chart z) (coverTangent ν C.chart z v) +
            (ell : ℝ) * ASDGeometry.angularCoefficient z.val v) •
              D (rankTwoLift E C s z.val) =
          C.unitaryFrame z (A₀ s (coverPoint ν C.chart z) (coverTangent ν C.chart z v))) →
    ∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ (z : OffAxisSource (G := G) ν C.chart) (v : Model 4),
        let q := coverPoint ν C.chart z
        let w := coverTangent ν C.chart z v
        let L := rankTwoLift E C s
        let r := a q w + (ell : ℝ) * angularCoefficient z.val v
        let P := D (L z.val)
        let Y := fderiv ℝ L z.val v
        (C.unitaryFrame z).symm (Y + r • P) = A₀ s q w ∧
        ∀ δ : ℝ,
          Y + (r + δ) • P = C.unitaryFrame z (A₀ s q w) + δ • P ∧
          (Y + (r + δ) • P) - (Y + r • P) = δ • P ∧
          (Y + (r + δ) • P = C.unitaryFrame z (A₀ s q w) ↔ δ • P = 0) := by
  intro K d G E ν omegaReal C A₀ a ell P₀ D hjet s hs z v q w L r P Y
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have horig : Y + r • P = C.unitaryFrame z (A₀ s q w) :=
    hjet s hs z v
  constructor
  · rw [horig]
    exact (C.unitaryFrame z).symm_apply_apply _
  intro δ
  have hsum : Y + (r + δ) • P = (Y + r • P) + δ • P := by
    rw [add_smul, add_assoc]
  have hshift : Y + (r + δ) • P = C.unitaryFrame z (A₀ s q w) + δ • P := by
    rw [hsum, horig]
  refine ⟨hshift, ?_, ?_⟩
  · rw [hsum, add_sub_cancel_left]
  · rw [hshift]
    constructor
    · intro he
      exact add_left_cancel (he.trans (add_zero _).symm)
    · intro he
      rw [he, add_zero]

/-- For a fixed signed coefficient, extension across the axis uses
only the local equalities on punctured balls. In particular there is
no smoothness premise for the singular covector on the axis. -/
private theorem extendSignedJet :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omegaReal : ℝ} (C : OrbifoldChart E ν omegaReal)
    (A₀ : E.NativeConnection) (J : ASDAdjoint.Geometry E)
    (Dref : NativeAdjointConnection E J A₀),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let U := uniformizingSource G ν C.chart
    let T := OffAxisSource (G := G) ν C.chart
    let Φ := uniformizingMap G ν C.chart
    let j := (Subtype.val : Complement G → Completion.Ambient d)
    let b' := fun q : Complement G => (b (j q)).comp (mfderiv (𝓡 4) (𝓡 4) j q)
    ∀ (W : Set (Model 2)), IsOpen W →
    ∀ B₀ : Model 4 → Model 4 →L[ℝ] ℝ,
    ContDiffOn ℝ ∞ B₀ (baseCoordinates ⁻¹' W) →
    (∀ z ∈ U, normalProjection z = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
        w ∈ U ∧ baseCoordinates w ∈ W ∧
        (normalProjection w ≠ 0 → ∀ v, b (Φ w) (uniformizingDerivative G ν C.chart w
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) = B₀ w v)) →
    ∀ A : Model 2 → Model 2 →L[ℝ] ℝ, ContDiff ℝ ∞ A →
    ∀ ρ : ℝ, 0 < ρ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) →
    ∀ η : (∀ q : Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (x : Model 4) (hx : x ∈ C.chart.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0))
      (v : Model 4),
      η (normalChartPoint G C.chart x hx hn) (normalChartVector G C.chart x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A (baseCoordinates x) (baseCoordinates v))) →
    let a := fun q : Complement G => b' q - omegaReal • η q
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    let D := fun v : SU2Model => Complex.I • ((2 : ℂ) • P₀ v - v)
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ (z : T) (v : Model 4),
        fderiv ℝ (rankTwoLift E C s) z.val v +
          (a (coverPoint ν C.chart z) (coverTangent ν C.chart z v) +
            (C.ell : ℝ) * angularCoefficient z.val v) •
              D (rankTwoLift E C s z.val) =
          C.unitaryFrame z (A₀ s (coverPoint ν C.chart z) (coverTangent ν C.chart z v))) →
    ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
      CoverConnectionCondition E C J A₀ Dref B := by
  intro K d G E ν omegaReal C A₀ J Dref b hb U T Φ j b' W hW B₀ hB₀ hballs A hA
    ρ hρ χ hχ hone η hη a P₀ D hjet
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  exact theCorrectedReferenceJetGivesTheNativeCoverConnection
    E C A₀ J Dref b hb W hW B₀ hB₀ hballs A hA ρ hρ χ hχ hone η hη hjet

/-- A single signed physical jet yields the native cover connection
and the lifted equation in both frames, including its response to a
change of scalar coefficient. -/
theorem thePhysicalJetAndItsPerturbationsOnTheSameReferenceCover :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omegaReal : ℝ} (C : OrbifoldChart E ν omegaReal)
    (A₀ : E.NativeConnection) (J : ASDAdjoint.Geometry E)
    (Dref : NativeAdjointConnection E J A₀),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let Ω := uniformizingSource G ν C.chart
    let Φ := uniformizingMap G ν C.chart
    let j := (Subtype.val : Complement G → Completion.Ambient d)
    let b' := fun q : Complement G => (b (j q)).comp (mfderiv (𝓡 4) (𝓡 4) j q)
    ∀ (W : Set (Model 2)), IsOpen W →
    ∀ B₀ : Model 4 → Model 4 →L[ℝ] ℝ,
    ContDiffOn ℝ ∞ B₀ (baseCoordinates ⁻¹' W) →
    (∀ z ∈ Ω, normalProjection z = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
        w ∈ Ω ∧ baseCoordinates w ∈ W ∧
        (normalProjection w ≠ 0 → ∀ v, b (Φ w) (uniformizingDerivative G ν C.chart w
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) = B₀ w v)) →
    ∀ A : Model 2 → Model 2 →L[ℝ] ℝ, ContDiff ℝ ∞ A →
    ∀ ρ : ℝ, 0 < ρ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) →
    ∀ η : (∀ q : Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (x : Model 4) (hx : x ∈ C.chart.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0))
      (v : Model 4),
      η (normalChartPoint G C.chart x hx hn) (normalChartVector G C.chart x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A (baseCoordinates x) (baseCoordinates v))) →
    let a := fun q : Complement G => b' q - omegaReal • η q
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
    let H := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) →
    (∀ (s : OriginalSection E)
      (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
      (q : ASDGeometry.Complement G),
      F q (A₀ s q (X q)) =
        mvfderiv (𝓡 4) (fun y => F y (s y)) q (X q) +
          a q (X q) • H (F q (s q))) →
    ∀ (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    C.ell = ell →
    let θ := fun x : Model 4 =>
      CompatibleCover.normalPhase (ASDGeometry.normalProjection x)
    (∀ z : OffAxisSource (G := G) ν C.chart,
      C.unitaryFrame z = (F (coverPoint ν C.chart z)).trans (U (θ z.val))) →
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    let D := fun v : SU2Model => Complex.I • ((2 : ℂ) • P₀ v - v)
    (∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
      CoverConnectionCondition E C J A₀ Dref B) ∧
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ (z : OffAxisSource (G := G) ν C.chart) (v : Model 4),
        let q := coverPoint ν C.chart z
        let w := coverTangent ν C.chart z v
        let L := rankTwoLift E C s
        let r := a q w + (ell : ℝ) * angularCoefficient z.val v
        let P := D (L z.val)
        let Y := fderiv ℝ L z.val v
        (C.unitaryFrame z).symm (Y + r • P) = A₀ s q w ∧
        ∀ δ : ℝ,
          Y + (r + δ) • P = C.unitaryFrame z (A₀ s q w) + δ • P ∧
          (Y + (r + δ) • P) - (Y + r • P) = δ • P ∧
          (Y + (r + δ) • P = C.unitaryFrame z (A₀ s q w) ↔ δ • P = 0)) ∧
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
          fderiv ℝ R z.val v + a q w • D (R z.val) = F q (A₀ s q w)) ∧
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ z : OffAxisSource (G := G) ν C.chart,
        let q := coverPoint ν C.chart z
        (∀ w : TangentSpace (𝓡 4) q, A₀ s q w = 0) ↔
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
          C.unitaryFrame z (A₀ s (coverPoint ν C.chart z) (coverTangent ν C.chart z v)) := by
  intro K d G E ν omegaReal C A₀ J Dref b hb Ω Φ j b' W hW B₀ hB₀ hballs A hA
    ρ hρ χ hχ hone η hη a F H hF hcoord ell U hu hi hell θ hframe P₀ D
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨hjets, hparallel, hjet⟩ :=
    theActualRankTwoLiftHasTheSignedAngularConnectionFormula
      E C F a A₀ hF hcoord ell U hu hi hframe
  have hδ := perturbationReadout E C A₀ a ell hjet
  refine ⟨?_, hδ, hjets, hparallel, hjet⟩
  refine extendSignedJet E C A₀ J Dref b hb W hW B₀ hB₀ hballs
    A hA ρ hρ χ hχ hone η hη ?_
  intro s hs z v
  rw [hell]
  exact hjet s hs z v

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omegaReal : ℝ} (C : OrbifoldChart E ν omegaReal)
    (A₀ : E.NativeConnection) (J : ASDAdjoint.Geometry E)
    (Dref : NativeAdjointConnection E J A₀),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (b : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => b t.proj t.2) →
    let Ω := uniformizingSource G ν C.chart
    let Φ := uniformizingMap G ν C.chart
    let j := (Subtype.val : Complement G → Completion.Ambient d)
    let b' := fun q : Complement G => (b (j q)).comp (mfderiv (𝓡 4) (𝓡 4) j q)
    ∀ (W : Set (Model 2)), IsOpen W →
    ∀ B₀ : Model 4 → Model 4 →L[ℝ] ℝ,
    ContDiffOn ℝ ∞ B₀ (baseCoordinates ⁻¹' W) →
    (∀ z ∈ Ω, normalProjection z = 0 →
      ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
        w ∈ Ω ∧ baseCoordinates w ∈ W ∧
        (normalProjection w ≠ 0 → ∀ v, b (Φ w) (uniformizingDerivative G ν C.chart w
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) = B₀ w v)) →
    ∀ A : Model 2 → Model 2 →L[ℝ] ℝ, ContDiff ℝ ∞ A →
    ∀ ρ : ℝ, 0 < ρ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) →
    ∀ η : (∀ q : Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (x : Model 4) (hx : x ∈ C.chart.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0))
      (v : Model 4),
      η (normalChartPoint G C.chart x hx hn) (normalChartVector G C.chart x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A (baseCoordinates x) (baseCoordinates v))) →
    let a := fun q : Complement G => b' q - omegaReal • η q
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
    let H := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) →
    (∀ (s : OriginalSection E)
      (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
      (q : ASDGeometry.Complement G),
      F q (A₀ s q (X q)) =
        mvfderiv (𝓡 4) (fun y => F y (s y)) q (X q) +
          a q (X q) • H (F q (s q))) →
    ∀ (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    C.ell = ell →
    let θ := fun x : Model 4 =>
      CompatibleCover.normalPhase (ASDGeometry.normalProjection x)
    (∀ z : OffAxisSource (G := G) ν C.chart,
      C.unitaryFrame z = (F (coverPoint ν C.chart z)).trans (U (θ z.val))) →
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    let D := fun v : SU2Model => Complex.I • ((2 : ℂ) • P₀ v - v)
    (∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
      CoverConnectionCondition E C J A₀ Dref B) ∧
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ (z : OffAxisSource (G := G) ν C.chart) (v : Model 4),
        let q := coverPoint ν C.chart z
        let w := coverTangent ν C.chart z v
        let L := rankTwoLift E C s
        let r := a q w + (ell : ℝ) * angularCoefficient z.val v
        let P := D (L z.val)
        let Y := fderiv ℝ L z.val v
        (C.unitaryFrame z).symm (Y + r • P) = A₀ s q w ∧
        ∀ δ : ℝ,
          Y + (r + δ) • P = C.unitaryFrame z (A₀ s q w) + δ • P ∧
          (Y + (r + δ) • P) - (Y + r • P) = δ • P ∧
          (Y + (r + δ) • P = C.unitaryFrame z (A₀ s q w) ↔ δ • P = 0)) ∧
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
          fderiv ℝ R z.val v + a q w • D (R z.val) = F q (A₀ s q w)) ∧
    (∀ s : OriginalSection E, SmoothOriginalSection E s →
      ∀ z : OffAxisSource (G := G) ν C.chart,
        let q := coverPoint ν C.chart z
        (∀ w : TangentSpace (𝓡 4) q, A₀ s q w = 0) ↔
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
          C.unitaryFrame z (A₀ s (coverPoint ν C.chart z) (coverTangent ν C.chart z v)) := thePhysicalJetAndItsPerturbationsOnTheSameReferenceCover.{u}

end KnotHolonomy.ProofExecution20261113.OriginalThePhysicalJetAndItsPerturbationsOnTheSameReferenceCover
