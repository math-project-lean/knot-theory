import KnotHolonomy.ProofExecution20261113.OriginalTheNormalChartEquationDeterminesTheSmoothReferenceCoverForm
import KnotHolonomy.ProofExecution20261113.OriginalNormalCoefficientInducesTheActualSkewAdjointOneForm
import KnotHolonomy.ProofExecution20261113.OriginalRankTwoCoverCoefficientsGiveTheActualNativeAdjointCondition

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
open KnotHolonomy.ProofExecution20261113.OriginalTheNormalChartEquationDeterminesTheSmoothReferenceCoverForm
open KnotHolonomy.ProofExecution20261113.OriginalNormalCoefficientInducesTheActualSkewAdjointOneForm
open KnotHolonomy.ProofExecution20261113.OriginalRankTwoCoverCoefficientsGiveTheActualNativeAdjointCondition

namespace KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedReferenceJetGivesTheNativeCoverConnection

universe u

private abbrev Form := Model 4 →L[ℝ] ℝ
private abbrev RealEnd := SU2Model →L[ℝ] SU2Model
private abbrev AdEnd := AdjointModel →L[ℝ] AdjointModel
private abbrev AdForm := Model 4 →L[ℝ] AdEnd

private abbrev op (t : AdjointModel) := AdjointFiber.toEnd SU2Model t

/-- The rank-two operator used by the native connection has real
scalars. Keep the underlying complex map to distribute the real
coefficient through the second term in the commutator. -/
private def rankAction (A : AdjointModel) (r : ℝ) : RealEnd :=
  r • (AdjointFiber.toEnd SU2Model A).restrictScalars ℝ

private theorem commutatorValue
    (D : SU2Model →L[ℂ] SU2Model) (A : AdjointModel)
    (hA : op A = D) (r : ℝ) (t : AdjointModel) (w : SU2Model) :
    rankAction A r (op t w) - op t (rankAction A r w) =
      r • (D (op t w) - op t (D w)) := by
  change r • op A (op t w) - op t (r • op A w) = _
  rw [hA, ContinuousLinearMap.map_smul_of_tower, smul_sub]

/-- Characterize an entire adjoint one-form by testing the rank-two
commutator. The characterization is valid also at zeros of c, so it
does not divide by a coefficient or by an angular speed. -/
private theorem commutatorCriterion
    (D : SU2Model →L[ℂ] SU2Model) (A : AdjointModel)
    (hA : op A = D) (c : Form) (B : AdForm)
    (he : ∀ (v : Model 4) (t : AdjointModel) (w : SU2Model),
      op (B v t) w = c v • (D (op t w) - op t (D w)))
    (hu : ∀ K : AdForm,
      (∀ (v : Model 4) (t : AdjointModel) (w : SU2Model),
        op (K v t) w = c v • (D (op t w) - op t (D w))) → K = B)
    (K : AdForm) :
    K = B ↔ ∀ (v : Model 4) (t : AdjointModel) (w : SU2Model),
      op (K v t) w =
        rankAction A (c v) (op t w) - op t (rankAction A (c v) w) := by
  constructor
  · intro h v t w
    rw [h, he v t w, commutatorValue D A hA]
  intro hk
  apply hu
  intro v t w
  exact (hk v t w).trans (commutatorValue D A hA (c v) t w)

/-- The germ of the extended scalar coefficient determines the
operator-valued germs on both representations. The two expressions
have the same sign before forming the adjoint commutator. -/
private theorem actionGerms
    (A : AdjointModel) (L : AdEnd) (c : Model 4 → Form) (B : Model 4 → AdForm)
    (hB : ∀ z v, B z v = c z v • L)
    (z : Model 4) (V : Model 4 → Model 4) (f : Model 4 → ℝ)
    (he : (fun w => c w (V w)) =ᶠ[𝓝 z] f) :
    (fun w => rankAction A (c w (V w))) =ᶠ[𝓝 z] (fun w => rankAction A (f w)) ∧
    (fun w => B w (V w)) =ᶠ[𝓝 z] (fun w => f w • L) ∧
    ∀ n : ℕ,
      iteratedFDeriv ℝ n (fun w => rankAction A (c w (V w))) z =
        iteratedFDeriv ℝ n (fun w => rankAction A (f w)) z ∧
      iteratedFDeriv ℝ n (fun w => B w (V w)) z =
        iteratedFDeriv ℝ n (fun w => f w • L) z := by
  have hh : (fun w => rankAction A (c w (V w))) =ᶠ[𝓝 z]
      (fun w => rankAction A (f w)) := by
    filter_upwards [he] with w hw
    exact congrArg (rankAction A) hw
  have hb : (fun w => B w (V w)) =ᶠ[𝓝 z] (fun w => f w • L) := by
    filter_upwards [he] with w hw
    exact (hB w (V w)).trans (congrArg (fun r : ℝ => r • L) hw)
  exact ⟨hh, hb, fun n => ⟨(hh.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds,
    (hb.iteratedFDeriv (𝕜 := ℝ) n).self_of_nhds⟩⟩

/-- A test with a fixed rank-two vector detects the full adjoint
derivative even on the axis, where no rank-two lift is prescribed.
The derivative on the right only concerns the endomorphism field. -/
private def detectsDerivative
    (H : Model 4 → Model 4 → RealEnd) (B : Model 4 → AdForm) : Prop :=
  ∀ (W : Set (Model 4)) (z v : Model 4) (T : Model 4 → AdjointModel),
    UniqueDiffWithinAt ℝ W z → DifferentiableWithinAt ℝ T W z →
    ∀ R : AdjointModel, fderivWithin ℝ T W z v + B z v (T z) = R ↔
      ∀ w : SU2Model, op R w + op (T z) (H z v w) =
        fderivWithin ℝ (fun x => op (T x) w) W z v +
          H z v (op (T z) w)

private theorem transportTests
    (D : SU2Model →L[ℂ] SU2Model) (A : AdjointModel)
    (hA : op A = D) (c : Model 4 → Form) (B : Model 4 → AdForm)
    (ht : ∀ (W : Set (Model 4)) (z v : Model 4) (T : Model 4 → AdjointModel),
      UniqueDiffWithinAt ℝ W z → DifferentiableWithinAt ℝ T W z →
      ∀ R : AdjointModel, fderivWithin ℝ T W z v + B z v (T z) = R ↔
        ∀ w : SU2Model, op R w + op (T z) (c z v • D w) =
          fderivWithin ℝ (fun x => op (T x) w) W z v +
            c z v • D (op (T z) w)) :
    detectsDerivative (fun z v => rankAction A (c z v)) B := by
  intro W z v T hW hT R
  have he (w : SU2Model) :
      rankAction A (c z v) w = c z v • D w := by
    change c z v • op A w = _
    rw [hA]
  constructor
  · intro h w
    change op R w + op (T z) (rankAction A (c z v) w) =
      fderivWithin ℝ (fun x => op (T x) w) W z v +
        rankAction A (c z v) (op (T z) w)
    rw [he w, he (op (T z) w)]
    exact (ht W z v T hW hT R).mp h w
  intro h
  apply (ht W z v T hW hT R).mpr
  intro w
  rw [← he w, ← he (op (T z) w)]
  exact h w

/-- Retain a simultaneous choice of generator, skew coefficient and
rank-two action. This also fixes the adjoint coefficient on the axis,
where the rank-two lift of an arbitrary section is not prescribed. -/
private theorem simultaneousCoefficients
    (U : Set (Model 4)) (c : Model 4 → Form) (hc : ContDiffOn ℝ ∞ c U) :
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    let D := fun v : SU2Model => Complex.I • ((2 : ℂ) • P₀ v - v)
    ∃ (A : AdjointModel) (L : AdEnd) (B : Model 4 → AdForm),
      let H := fun z v : Model 4 => rankAction A (c z v)
      ‖A‖ ^ 2 = 1 ∧
      (∀ (z v : Model 4) (w : SU2Model), H z v w = c z v • D w) ∧
      ContDiffOn ℝ ∞ B U ∧
      detectsDerivative H B ∧
      (∀ z v : Model 4, B z v A = 0) ∧
      (∀ (z v : Model 4) (S T : AdjointModel),
        inner ℝ (B z v S) T + inner ℝ S (B z v T) = 0) ∧
      (∀ (z : Model 4) (K : AdForm), K = B z ↔
        ∀ (v : Model 4) (t : AdjointModel) (w : SU2Model),
          op (K v t) w = H z v (op t w) - op t (H z v w)) ∧
      (∀ (z v : Model 4) (T : AdjointModel),
        inner ℝ (B z v (B z v T)) T = -(c z v ^ 2 * ‖L T‖ ^ 2)) ∧
      (∀ (z v : Model 4) (S T dS dT : AdjointModel),
        inner ℝ (dS + B z v S) T + inner ℝ S (dT + B z v T) =
          inner ℝ dS T + inner ℝ S dT) ∧
      ∀ (z : Model 4) (V : Model 4 → Model 4) (f : Model 4 → ℝ),
        (fun w => c w (V w)) =ᶠ[𝓝 z] f →
        (fun w => H w (V w)) =ᶠ[𝓝 z] (fun w => rankAction A (f w)) ∧
        (fun w => B w (V w)) =ᶠ[𝓝 z] (fun w => f w • L) ∧
        ∀ n : ℕ,
          iteratedFDeriv ℝ n (fun w => H w (V w)) z =
            iteratedFDeriv ℝ n (fun w => rankAction A (f w)) z ∧
          iteratedFDeriv ℝ n (fun w => B w (V w)) z =
            iteratedFDeriv ℝ n (fun w => f w • L) z := by
  intro P₀ D
  obtain ⟨D₀, A, L, B, hD, _hDskew, hA, hnorm, _hL, _hLskew, hB, hgen, hskew,
    heval, henergy, hmetric, huniq, hproduct⟩ :=
    normalCoefficientInducesTheActualSkewAdjointOneForm U c hc
  have hact (z v : Model 4) (w : SU2Model) :
      rankAction A (c z v) w = c z v • D w := by
    change c z v • AdjointFiber.toEnd SU2Model A w = _
    rw [hA, hD w]
  have htest := transportTests D₀ A hA c B
    (fun W z v T hW hT => (hproduct W z v T hW hT).2)
  refine ⟨A, L, B, hnorm, hact, hB, htest, fun z v => (hgen z v).2, hskew,
    ?_, henergy, hmetric, ?_⟩
  · intro z K
    exact commutatorCriterion D₀ A hA (c z) (B z) (heval z) (huniq z) K
  exact actionGerms A L c B (fun z v => (hgen z v).1)

/-- Apply the original rank-two test to the actual lift. All smooth
sections are tested in the same frame, and the extension is evaluated
only at the off-axis point of that test. -/
private theorem nativeConditionOfReadout :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) {ν : ℕ} {omegaReal : ℝ} (C : OrbifoldChart E ν omegaReal)
    (A₀ : E.NativeConnection) (J : ASDAdjoint.Geometry E)
    (Dref : NativeAdjointConnection E J A₀),
    letI := G.ambientCharts
    letI := G.ambientManifold
    let U := uniformizingSource G ν C.chart
    let T := OffAxisSource (G := G) ν C.chart
    ∀ (c : Model 4 → Form) (read : T → Model 4 → ℝ),
    ContDiffOn ℝ ∞ c U →
    (∀ (z : T) (v : Model 4), c z.val v = read z v) →
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    let D := fun v : SU2Model => Complex.I • ((2 : ℂ) • P₀ v - v)
    (∀ σ : OriginalSection E, SmoothOriginalSection E σ →
      ∀ (z : T) (v : Model 4),
        fderiv ℝ (rankTwoLift E C σ) z.val v +
          read z v • D (rankTwoLift E C σ z.val) =
            C.unitaryFrame z (A₀ σ (coverPoint ν C.chart z) (coverTangent ν C.chart z v))) →
    ∃ (B : Model 4 → AdForm) (A : AdjointModel) (L : AdEnd),
      let H := fun z v : Model 4 => rankAction A (c z v)
      CoverConnectionCondition E C J A₀ Dref B ∧
      detectsDerivative H B ∧
      ‖A‖ ^ 2 = 1 ∧
      (∀ z v : Model 4, B z v A = 0) ∧
      (∀ (z : T) (v : Model 4) (u : SU2Model),
        H z.val v u = read z v • D u) ∧
      (∀ (z : Model 4) (K : AdForm), K = B z ↔
        ∀ (v : Model 4) (t : AdjointModel) (w : SU2Model),
          op (K v t) w = H z v (op t w) - op t (H z v w)) ∧
      ∀ (z : Model 4) (V : Model 4 → Model 4) (f : Model 4 → ℝ),
        (fun w => c w (V w)) =ᶠ[𝓝 z] f →
        (fun w => H w (V w)) =ᶠ[𝓝 z] (fun w => rankAction A (f w)) ∧
        (fun w => B w (V w)) =ᶠ[𝓝 z] (fun w => f w • L) ∧
        ∀ n : ℕ,
          iteratedFDeriv ℝ n (fun w => H w (V w)) z =
            iteratedFDeriv ℝ n (fun w => rankAction A (f w)) z ∧
          iteratedFDeriv ℝ n (fun w => B w (V w)) z =
            iteratedFDeriv ℝ n (fun w => f w • L) z := by
  intro K d G E ν omegaReal C A₀ J Dref U T c read hc he P₀ D hjet
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨A, L, B, hnorm, hact, hB, htest, hparallel, hskew, hcomm,
    _henergy, _hmetric, hgerms⟩ := simultaneousCoefficients U c hc
  let H := fun z v : Model 4 => rankAction A (c z v)
  have hread (z : T) (v : Model 4) (w : SU2Model) :
      H z.val v w = read z v • D w := by
    exact (hact z.val v w).trans (congrArg (fun r : ℝ => r • D w) (he z v))
  refine ⟨B, A, L, ?_, htest, hnorm, hparallel, hread, hcomm, hgerms⟩
  refine rank_two_cover_coefficients_give_the_actual_native_adjoint_condition
    E J C A₀ Dref B H hB (fun z _hz => hskew z) ?_ ?_
  · intro z
    exact (hcomm z.val (B z.val)).mp rfl
  intro σ hσ z v
  rw [hread z v]
  exact hjet σ hσ z v

theorem theCorrectedReferenceJetGivesTheNativeCoverConnection :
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
    let read := fun (z : T) (v : Model 4) =>
      a (coverPoint ν C.chart z) (coverTangent ν C.chart z v) +
        (C.ell : ℝ) * angularCoefficient z.val v
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    let D := fun v : SU2Model => Complex.I • ((2 : ℂ) • P₀ v - v)
    (∀ σ : OriginalSection E, SmoothOriginalSection E σ →
      ∀ (z : T) (v : Model 4),
        fderiv ℝ (rankTwoLift E C σ) z.val v +
          read z v • D (rankTwoLift E C σ z.val) =
            C.unitaryFrame z (A₀ σ (coverPoint ν C.chart z) (coverTangent ν C.chart z v))) →
    ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
      CoverConnectionCondition E C J A₀ Dref B := by
  intro K d G E ν omegaReal C A₀ J Dref b hb U T Φ j b' W hW B₀ hB₀ hballs A hA ρ hρ
    χ hχ hone η hη a read P₀ D hjet
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨c, hc, hread, _hrest⟩ :=
    theNormalChartEquationDeterminesTheSmoothReferenceCoverForm
      G ν C.positive_order C.chart b hb W hW B₀ hB₀ hballs A hA ρ hρ χ hχ hone
      C.ell omegaReal C.original_cover_integrality η hη
  obtain ⟨B, _axis, _L, hcondition, _hmore⟩ :=
    nativeConditionOfReadout E C A₀ J Dref c read hc hread hjet
  exact ⟨B, hcondition⟩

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
    let read := fun (z : T) (v : Model 4) =>
      a (coverPoint ν C.chart z) (coverTangent ν C.chart z v) +
        (C.ell : ℝ) * angularCoefficient z.val v
    let P₀ := fun v : SU2Model => (WithLp.toLp 2 ![v 0, 0] : SU2Model)
    let D := fun v : SU2Model => Complex.I • ((2 : ℂ) • P₀ v - v)
    (∀ σ : OriginalSection E, SmoothOriginalSection E σ →
      ∀ (z : T) (v : Model 4),
        fderiv ℝ (rankTwoLift E C σ) z.val v +
          read z v • D (rankTwoLift E C σ z.val) =
            C.unitaryFrame z (A₀ σ (coverPoint ν C.chart z) (coverTangent ν C.chart z v))) →
    ∃ B : Model 4 → Model 4 →L[ℝ] AdjointModel →L[ℝ] AdjointModel,
      CoverConnectionCondition E C J A₀ Dref B := theCorrectedReferenceJetGivesTheNativeCoverConnection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheCorrectedReferenceJetGivesTheNativeCoverConnection
