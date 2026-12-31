import KnotHolonomy.ProofExecution20261113.OriginalCanonicalVolumeAndAdjointLeaveOnlyTheSameAtlasFields
import KnotHolonomy.ProofExecution20261113.OriginalThePhysicalJetAndItsPerturbationsOnTheSameReferenceCover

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
open OriginalThePhysicalJetAndItsPerturbationsOnTheSameReferenceCover
open OriginalCanonicalVolumeAndAdjointLeaveOnlyTheSameAtlasFields

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameReducedAtlasAndItsJointReference

universe u

/-- Equality of frames gives equality of coordinate functions on the
entire complement. Thus the derivative can be transported even when
a section has no differentiability hypothesis at the point. -/
private theorem outerCoordinates :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
    (∀ (q : Complement G) (v : E.Fiber q),
      F q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) →
    let Co := fun (σ : ∀ p, E.Fiber p) (q : Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    ∀ (σ : OriginalSection E),
      Co σ = (fun y => F y (σ y)) := by
  intro K d G E F houter Co σ
  funext q
  exact (houter q (σ q)).symm

/-- In the native equation, transport the section and the output
section separately. Their base points agree but their fiber values
need not agree. -/
private theorem coordinateEquation :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
    (∀ (q : Complement G) (v : E.Fiber q),
      F q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) →
    ∀ (A₀ : E.NativeConnection)
      (a : ∀ q : Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    let Co := fun (σ : ∀ p, E.Fiber p) (q : Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let H := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    (∀ (σ : ∀ p, E.Fiber p)
      (X : ∀ p : Complement G, TangentSpace (𝓡 4) p)
      (q : Complement G),
      Co (fun y => A₀ σ y (X y)) q =
        mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • H (Co σ q)) →
    ∀ (s : OriginalSection E)
      (X : ∀ p : Complement G, TangentSpace (𝓡 4) p)
      (q : Complement G),
      F q (A₀ s q (X q)) =
        mvfderiv (𝓡 4) (fun y => F y (s y)) q (X q) +
          a q (X q) • H (F q (s q)) := by
  intro K d G E F houter A₀ a Co H hcoord s X q
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hs : Co s = (fun y => F y (s y)) :=
    outerCoordinates E F houter s
  have hAs : Co (fun y => A₀ s y (X y)) = (fun y => F y (A₀ s y (X y))) :=
    outerCoordinates E F houter (fun y => A₀ s y (X y))
  have heq := hcoord s X q
  rw [hAs, hs] at heq
  exact heq

/-- Move the angular equation with its source-membership proof.
Rewriting after selecting the point would leave a dependent tangent
vector in the old chart. -/
private theorem transportAngularEquation :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (C D : AdaptedNormalChart G), C = D →
    ∀ (χ : ℝ → ℝ) (A : Model 2 → Model 2 →L[ℝ] ℝ),
    ∀ η : (∀ q : Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (x : Model 4) (hx : x ∈ D.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0))
      (v : Model 4),
      η (normalChartPoint G D x hx hn) (normalChartVector G D x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A (baseCoordinates x) (baseCoordinates v))) →
    ∀ (x : Model 4) (hx : x ∈ C.chart.source) (hn : ¬ (x 2 = 0 ∧ x 3 = 0))
      (v : Model 4),
      η (normalChartPoint G C x hx hn) (normalChartVector G C x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v + A (baseCoordinates x) (baseCoordinates v)) := by
  intro K d G C D hCD χ A η hη
  subst D
  exact hη

/-- The normal chart comes from the prescribed reduction. The same
physical reference is extended for every member of the supplied atlas,
with the given weight and without changing the native adjoint data. -/
private theorem arbitraryAdjointConnection :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omegaReal : ℝ}
    (D : ASDGeometry.MetricData G) (red : ASDReference.NormalReduction E)
    (atlas : OrbifoldAtlas E ν omegaReal),
    ASDReference.AtlasReductionCondition E D red atlas →
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (W : Completion.Surface d → Set (Model 2)),
    (∀ t, IsOpen (W t)) →
    (∀ t, ContDiff ℝ ∞ (D.normalConnections t)) →
    ∀ (α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => α t.proj t.2) →
    (∀ t : Completion.Surface d,
      let C := (atlas.charts t).chart
      let Ω := uniformizingSource G ν C
      let Φ := uniformizingMap G ν C
      ∃ B₀ : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B₀ (baseCoordinates ⁻¹' W t) ∧
        ∀ z ∈ Ω, normalProjection z = 0 →
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ Ω ∧ baseCoordinates w ∈ W t ∧
            (normalProjection w ≠ 0 → ∀ v : Model 4,
              α (Φ w) (uniformizingDerivative G ν C w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) = B₀ w v)) →
    ∀ ρ : ℝ, 0 < ρ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) →
    ∀ η : (∀ q : Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (t : Completion.Surface d) (x : Model 4)
      (hx : x ∈ (D.normalCharts t).chart.source)
      (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
      η (normalChartPoint G (D.normalCharts t) x hx hn)
        (normalChartVector G (D.normalCharts t) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v +
            D.normalConnections t (baseCoordinates x) (baseCoordinates v))) →
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
    (∀ (q : Complement G) (v : E.Fiber q),
      F q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) →
    (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) →
    ∀ (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    (∀ t, (atlas.charts t).ell = ell) →
    (∀ t : Completion.Surface d,
      let C := atlas.charts t
      let θ := fun z : OffAxisSource (G := G) ν C.chart =>
        CompatibleCover.normalPhase (normalProjection z.val)
      ∀ z : OffAxisSource (G := G) ν C.chart,
        C.unitaryFrame z = (F (coverPoint ν C.chart z)).trans (U (θ z))) →
    ∀ (A₀ : E.NativeConnection),
    let a := fun q : Complement G =>
      (α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : Complement G → Completion.Ambient d) q) - omegaReal • η q
    let Co := fun (σ : ∀ p, E.Fiber p) (q : Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let H := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    (∀ (σ : ∀ p, E.Fiber p)
      (X : ∀ p : Complement G, TangentSpace (𝓡 4) p)
      (q : Complement G),
      Co (fun y => A₀ σ y (X y)) q =
        mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • H (Co σ q)) →
    ∀ (J : ASDAdjoint.Geometry E) (Dref : NativeAdjointConnection E J A₀)
      (t : Completion.Surface d),
      ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
        CoverConnectionCondition E (atlas.charts t) J A₀ Dref B := by
  intro K d G E ν omegaReal D red atlas hReduction W hW hA α hα haxis ρ hρ χ hχ hone
    η hη F houter hF ell U hu hi hell hframe A₀ a Co H hcoord J Dref t
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hchart : (atlas.charts t).chart = D.normalCharts t :=
    hReduction.1 t
  have hangular := transportAngularEquation G (atlas.charts t).chart (D.normalCharts t)
    hchart χ (D.normalConnections t) η (hη t)
  obtain ⟨B₀, hB₀, hballs⟩ := haxis t
  have heq := coordinateEquation E F houter A₀ a hcoord
  exact (thePhysicalJetAndItsPerturbationsOnTheSameReferenceCover
    E (atlas.charts t) A₀ J Dref α hα (W t) (hW t) B₀ hB₀ hballs
    (D.normalConnections t) (hA t) ρ hρ χ hχ hone η hangular F hF heq
    ell U hu hi (hell t) (hframe t)).1

/-- Apply the chart result to the native adjoint of the given smooth
connection. The ambient metric, normal reduction, cutoff and eta, and
the chart family are the witnesses furnished to the joint goal. -/
private theorem jointFromTheSuppliedAtlas :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omegaReal : ℝ}
    (D : ASDGeometry.MetricData G) (red : ASDReference.NormalReduction E)
    (atlas : OrbifoldAtlas E ν omegaReal),
    ASDReference.AtlasReductionCondition E D red atlas →
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (χ : ℝ → ℝ)
      (η : ∀ q : Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (A : ASDConfiguration.SmoothSU2Connection E),
    (∀ (J : ASDAdjoint.Geometry E) (Dref : NativeAdjointConnection E J A.val.val)
      (t : Completion.Surface d),
      ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
        CoverConnectionCondition E (atlas.charts t) J A.val.val Dref B) →
    ∀ (bd : ASDReference.BoundaryConnections (K := K))
      (Abar : ASDReference.AmbientConnection E),
    ASDGeometry.MetricConditions G ν D →
    CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ →
    ASDReference.AmbientSU2Condition E Abar →
    ASDReference.ParallelReduction E red Abar →
    ASDReference.AngularModelCondition E D red χ η →
    ASDReference.NormalReferenceEquation E red omegaReal η Abar A →
    ASDReference.EndReferenceCondition E bd A →
    ASDReference.JointReferenceExistenceGoal E ν omegaReal bd := by
  intro K d G E ν omegaReal D red atlas hReduction χ η A hcover bd Abar hmetric
    hsmooth hsu hpar hangular hnormal hend
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let J := AdjointGeometryConstruction.geometry E
  let Dref := NativeAdjointConnectionConstruction.nativeAdjointConnection E J A
  have hchosen := hcover J Dref
  obtain ⟨_choice, _volume, _chartVolume, _unique, _kappa, _geometry,
      _native, _smooth, _action, _lift, _domains, assemble⟩ :=
    canonicalVolumeAndAdjointLeaveOnlyTheSameAtlasFields
      G E D ν omegaReal bd red χ η Abar A
  exact assemble hmetric hsmooth hsu hpar hangular hnormal hend
    ⟨atlas, hReduction, hchosen⟩

/-- Before specializing to the canonical adjoint, retain the chartwise
extension for every native adjoint. The boundary and ambient reference
conditions are required only by the joint existence conclusion. -/
theorem theSameReducedAtlasAndItsJointReference :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omegaReal : ℝ}
    (D : ASDGeometry.MetricData G) (red : ASDReference.NormalReduction E)
    (atlas : OrbifoldAtlas E ν omegaReal),
    ASDReference.AtlasReductionCondition E D red atlas →
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (W : Completion.Surface d → Set (Model 2)),
    (∀ t, IsOpen (W t)) →
    (∀ t, ContDiff ℝ ∞ (D.normalConnections t)) →
    ∀ (α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => α t.proj t.2) →
    (∀ t : Completion.Surface d,
      let C := (atlas.charts t).chart
      let Ω := uniformizingSource G ν C
      let Φ := uniformizingMap G ν C
      ∃ B₀ : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B₀ (baseCoordinates ⁻¹' W t) ∧
        ∀ z ∈ Ω, normalProjection z = 0 →
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ Ω ∧ baseCoordinates w ∈ W t ∧
            (normalProjection w ≠ 0 → ∀ v : Model 4,
              α (Φ w) (uniformizingDerivative G ν C w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) = B₀ w v)) →
    ∀ ρ : ℝ, 0 < ρ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) →
    ∀ η : (∀ q : Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (t : Completion.Surface d) (x : Model 4)
      (hx : x ∈ (D.normalCharts t).chart.source)
      (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
      η (normalChartPoint G (D.normalCharts t) x hx hn)
        (normalChartVector G (D.normalCharts t) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v +
            D.normalConnections t (baseCoordinates x) (baseCoordinates v))) →
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
    (∀ (q : Complement G) (v : E.Fiber q),
      F q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) →
    (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) →
    ∀ (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    (∀ t, (atlas.charts t).ell = ell) →
    (∀ t : Completion.Surface d,
      let C := atlas.charts t
      let θ := fun z : OffAxisSource (G := G) ν C.chart =>
        CompatibleCover.normalPhase (normalProjection z.val)
      ∀ z : OffAxisSource (G := G) ν C.chart,
        C.unitaryFrame z = (F (coverPoint ν C.chart z)).trans (U (θ z))) →
    ∀ (A : ASDConfiguration.SmoothSU2Connection E),
    let a := fun q : Complement G =>
      (α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : Complement G → Completion.Ambient d) q) - omegaReal • η q
    let Co := fun (σ : ∀ p, E.Fiber p) (q : Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let H := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    (∀ (σ : ∀ p, E.Fiber p)
      (X : ∀ p : Complement G, TangentSpace (𝓡 4) p)
      (q : Complement G),
      Co (fun y => A.val.val σ y (X y)) q =
        mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • H (Co σ q)) →
    (∀ (J : ASDAdjoint.Geometry E) (Dref : NativeAdjointConnection E J A.val.val)
      (t : Completion.Surface d),
      ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
        CoverConnectionCondition E (atlas.charts t) J A.val.val Dref B) ∧
    ∀ (bd : ASDReference.BoundaryConnections (K := K))
      (Abar : ASDReference.AmbientConnection E),
    ASDGeometry.MetricConditions G ν D →
    CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ →
    ASDReference.AmbientSU2Condition E Abar →
    ASDReference.ParallelReduction E red Abar →
    ASDReference.AngularModelCondition E D red χ η →
    ASDReference.NormalReferenceEquation E red omegaReal η Abar A →
    ASDReference.EndReferenceCondition E bd A →
    ASDReference.JointReferenceExistenceGoal E ν omegaReal bd := by
  intro K d G E ν omegaReal D red atlas hReduction W hW hA α hα haxis ρ hρ χ hχ hone
    η hη F houter hF ell U hu hi hell hframe A a Co H hcoord
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  have hcover := arbitraryAdjointConnection E D red atlas hReduction W hW hA
    α hα haxis ρ hρ χ hχ hone η hη F houter hF ell U hu hi hell hframe
    A.val.val hcoord
  exact ⟨hcover, jointFromTheSuppliedAtlas E D red atlas hReduction χ η A hcover⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omegaReal : ℝ}
    (D : ASDGeometry.MetricData G) (red : ASDReference.NormalReduction E)
    (atlas : OrbifoldAtlas E ν omegaReal),
    ASDReference.AtlasReductionCondition E D red atlas →
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (W : Completion.Surface d → Set (Model 2)),
    (∀ t, IsOpen (W t)) →
    (∀ t, ContDiff ℝ ∞ (D.normalConnections t)) →
    ∀ (α : ∀ y : Completion.Ambient d, TangentSpace (𝓡 4) y →L[ℝ] ℝ),
    ContMDiff (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun t : TangentBundle (𝓡 4) (Completion.Ambient d) => α t.proj t.2) →
    (∀ t : Completion.Surface d,
      let C := (atlas.charts t).chart
      let Ω := uniformizingSource G ν C
      let Φ := uniformizingMap G ν C
      ∃ B₀ : Model 4 → Model 4 →L[ℝ] ℝ,
        ContDiffOn ℝ ∞ B₀ (baseCoordinates ⁻¹' W t) ∧
        ∀ z ∈ Ω, normalProjection z = 0 →
          ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.closedBall z r,
            w ∈ Ω ∧ baseCoordinates w ∈ W t ∧
            (normalProjection w ≠ 0 → ∀ v : Model 4,
              α (Φ w) (uniformizingDerivative G ν C w
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm v)) = B₀ w v)) →
    ∀ ρ : ℝ, 0 < ρ → ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ →
    (∀ t : ℝ, 0 ≤ t → t ≤ ρ / 2 → χ t = 1) →
    ∀ η : (∀ q : Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (t : Completion.Surface d) (x : Model 4)
      (hx : x ∈ (D.normalCharts t).chart.source)
      (hn : ¬ (x 2 = 0 ∧ x 3 = 0)) (v : Model 4),
      η (normalChartPoint G (D.normalCharts t) x hx hn)
        (normalChartVector G (D.normalCharts t) x hx hn v) =
        χ (normalRadius x) *
          (angularCoefficient x v +
            D.normalConnections t (baseCoordinates x) (baseCoordinates v))) →
    ∀ (F : ∀ q : ASDGeometry.Complement G, E.Fiber q ≃ₗᵢ[ℂ] SU2Model),
    (∀ (q : Complement G) (v : E.Fiber q),
      F q v = (E.outer (⟨q.val, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) →
    (∀ s : OriginalSection E, SmoothOriginalSection E s ↔
      ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun q => F q (s q))) →
    ∀ (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    (∀ t, (atlas.charts t).ell = ell) →
    (∀ t : Completion.Surface d,
      let C := atlas.charts t
      let θ := fun z : OffAxisSource (G := G) ν C.chart =>
        CompatibleCover.normalPhase (normalProjection z.val)
      ∀ z : OffAxisSource (G := G) ν C.chart,
        C.unitaryFrame z = (F (coverPoint ν C.chart z)).trans (U (θ z))) →
    ∀ (A : ASDConfiguration.SmoothSU2Connection E),
    let a := fun q : Complement G =>
      (α q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : Complement G → Completion.Ambient d) q) - omegaReal • η q
    let Co := fun (σ : ∀ p, E.Fiber p) (q : Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let H := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    (∀ (σ : ∀ p, E.Fiber p)
      (X : ∀ p : Complement G, TangentSpace (𝓡 4) p)
      (q : Complement G),
      Co (fun y => A.val.val σ y (X y)) q =
        mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • H (Co σ q)) →
    (∀ (J : ASDAdjoint.Geometry E) (Dref : NativeAdjointConnection E J A.val.val)
      (t : Completion.Surface d),
      ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
        CoverConnectionCondition E (atlas.charts t) J A.val.val Dref B) ∧
    ∀ (bd : ASDReference.BoundaryConnections (K := K))
      (Abar : ASDReference.AmbientConnection E),
    ASDGeometry.MetricConditions G ν D →
    CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ →
    ASDReference.AmbientSU2Condition E Abar →
    ASDReference.ParallelReduction E red Abar →
    ASDReference.AngularModelCondition E D red χ η →
    ASDReference.NormalReferenceEquation E red omegaReal η Abar A →
    ASDReference.EndReferenceCondition E bd A →
    ASDReference.JointReferenceExistenceGoal E ν omegaReal bd := theSameReducedAtlasAndItsJointReference.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameReducedAtlasAndItsJointReference
