import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndHasItsActualSignedProductRows
import KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.ChartLeviCivita

noncomputable section

open Set Filter Function Topology Manifold Bundle
open scoped Manifold ContDiff BigOperators
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows

universe u

def ExpectedWholeB2349 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    let g := S.metricData.metric
    let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
    ∀ (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      let T := fun q => (β q).toContinuousMultilinearMap
      CovariantSobolev.SmoothTensor ℝ T →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (_ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G side p hp
        let e := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame S side p hp 1
        let σ := ASDGeometry.endTimeSign side
        let J := fun k i j : Fin 4 => CovariantSobolev.jetAt ℝ g D T 1 q ![e k,e i,e j]
        let aDt := fun i : Fin 3 => J 0 0 i.succ
        let yJet := fun j i : Fin 3 => J j.succ 0 i.succ
        let rot : Fin 3 → ℝ := ![yJet 1 2 - yJet 2 1, yJet 2 0 - yJet 0 2, yJet 0 1 - yJet 1 0]
        let div := -(∑ i : Fin 3, yJet i i)
        let δ := fun i : Fin 4 => -(∑ j : Fin 4, J j j i)
        (∀ k i j, J k j i = -J k i j) ∧
        (∀ (k : Fin 4) (l : Fin 6),
          J k (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) =
            σ * J k (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l))
              (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))) ∧
        δ 0 = -div ∧
        (∀ i : Fin 3, δ i.succ = -(aDt i - σ * rot i)) ∧
        (∑ i : Fin 4, δ i ^ 2) = (∑ i : Fin 3, (aDt i - σ * rot i) ^ 2) + div ^ 2

open CovariantSobolev
open FirstCovariantTensor TrivialTensorChartSmoothness

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

open private actualTangentNorm actualTangentNormed alternateTensorCLM alternateTensor_value
  alternateForm pair_vector swap_pair_value tailConnection chartPairProject
  chartPairProject_line_rule chartPairProject_native_read chartOrientation_sign_eventually
  hodgeProjectionAt hodgeProjectionAt_value
  from KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout

attribute [local instance] actualTangentNorm actualTangentNormed

private theorem scalar_chart_pair_smooth {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (T : Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement G) ℝ) 2),
      SmoothTensor ℝ T → ∀ (q : ASDGeometry.Complement G) (i j : Fin 4),
      let c := extChartAt (𝓡 4) q
      ContDiffOn ℝ ∞ (fun z => T (c.symm z) ![chartFrame q z i, chartFrame q z j]) c.target := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro T hT q i j c
  have h := (original_smooth_iff_chart ℝ T).mp hT q (![i,j] : Fin 2 → Fin 4)
  apply h.congr
  intro z _
  apply congrArg (T (c.symm z))
  funext k
  fin_cases k <;> rfl

private theorem scalar_coordinate_field_smooth {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G) (u : Model 4),
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun y => (⟨y, nativeChartCoordinateField (𝓡 4) q u y⟩ :
          TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q u
  have hu : ContMDiffAt 𝓘(ℝ, Model 4) 𝓘(ℝ, Model 4).tangent ∞
      (fun z : Model 4 => (⟨z, (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u⟩ :
        TangentBundle 𝓘(ℝ, Model 4) (Model 4))) (extChartAt (𝓡 4) q q) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hu.mpullback_vectorField_preimage
    (contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model 4) q))
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source q)) (by simp)

private theorem scalar_coordinate_field_chart_read {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G) (u z : Model 4),
      z ∈ (extChartAt (𝓡 4) q).target →
      chartVector q (nativeChartCoordinateField (𝓡 4) q u) z = u := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q u z hz
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 4) hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  have hvalue := DFunLike.congr_fun h u
  unfold chartVector
  dsimp only
  rw [nativeChartCoordinateField_inverseChart (𝓡 4) q u hz]
  exact hvalue

private theorem scalar_first_chart_row {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (T : Tensor (n := 4) (V := Bundle.Trivial (ASDGeometry.Complement G) ℝ) 2)
      (hT : SmoothTensor ℝ T) (q : ASDGeometry.Complement G),
      let D := trivialNativeCovariantDerivative (M := ASDGeometry.Complement G) (𝓡 4) ℝ
      let c := extChartAt (𝓡 4) q
      let x := c q
      let U (z : Model 4) (i j : Fin 4) := T (c.symm z) ![chartFrame q z i, chartFrame q z j]
      ∀ l i j : Fin 4,
        firstTensor ℝ g D T hT q ![chartFrame q x l, chartFrame q x i, chartFrame q x j] =
          fderiv ℝ (fun z => U z i j) x (EuclideanSpace.basisFun (Fin 4) ℝ l) -
            tailConnection (fun k s => christoffel g q x k l s) (U x) i j := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro T hT q D c x U l i j
  let P := ASDGeometry.Complement G
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let X (i : Fin 4) : VectorField (n := 4) (M := P) := nativeChartCoordinateField (𝓡 4) q (b i)
  have hq : q ∈ c.source := mem_extChartAt_source q
  have hx : x ∈ c.target := c.map_source hq
  have hBack : c.symm x = q := c.left_inv hq
  have hXChart (k : Fin 4) (z : Model 4) (hz : z ∈ c.target) :
      X k (c.symm z) = chartFrame q z k :=
    nativeChartCoordinateField_inverseChart (𝓡 4) q (b k) hz
  have hXCenter (k : Fin 4) : X k q = chartFrame q x k :=
    (congrArg (fun p => (X k p : Model 4)) hBack).symm.trans (hXChart k x hx)
  have hXRead (k : Fin 4) :
      chartVector q (X k) =ᶠ[𝓝 x] fun _ => b k := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hx] with z hz
    exact scalar_coordinate_field_chart_read G q (b k) z hz
  let Γ : Fin 4 → Fin 4 → ℝ := fun k s => christoffel g q x k l s
  have hLC (k : Fin 4) : leviCivitaFormula g (X k) (X l) q =
      ∑ t : Fin 4, Γ t k • chartFrame q x t := by
    have hDeriv : fderiv ℝ (chartVector q (X k)) x = 0 := by
      rw [(hXRead k).fderiv_eq, fderiv_const_apply]
    have hBasis (r s : Fin 4) : (b r) s = if s = r then 1 else 0 := by
      simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
    change (∑ o : Fin 4, (((fderiv ℝ (chartVector q (X k)) x)
          (chartVector q (X l) x)) o +
        ∑ s : Fin 4, ∑ t : Fin 4, christoffel g q x o s t *
          (chartVector q (X l) x) s * (chartVector q (X k) x) t) • chartFrame q x o) = _
    simp only [hDeriv, (hXRead l).eq_of_nhds, (hXRead k).eq_of_nhds,
      zero_apply, PiLp.zero_apply, zero_add, hBasis, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Γ]
  let σ (p : P) : ℝ := T p ![X i p, X j p]
  have hLocalTuple (p : P) :
      (fun t : Fin 2 => X ((![i,j] : Fin 2 → Fin 4) t) p) = ![X i p, X j p] := by
    funext t
    fin_cases t <;> rfl
  have hσSmooth : ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ σ q := by
    have h := (contMDiffAt_trivial_section_iff (𝓡 4) ℝ _ _).mp
      (chartComponent_smoothAt ℝ T hT q (![i,j] : Fin 2 → Fin 4))
    change ContMDiffAt (𝓡 4) 𝓘(ℝ,ℝ) ∞ (fun p => T p (fun t => X (![i,j] t) p)) q at h
    simpa only [hLocalTuple, σ] using h
  have hσDerivative :
      mvfderiv (𝓡 4) σ q (X l q) = fderiv ℝ (fun z => U z i j) x (b l) := by
    have hScalar := chartScalar_directional q σ (hσSmooth.mdifferentiableAt (by simp)) (X l)
    have hNear : (fun z => σ (c.symm z)) =ᶠ[𝓝 x] fun z => U z i j := by
      filter_upwards [(isOpen_extChartAt_target q).mem_nhds hx] with z hz
      change T (c.symm z) ![X i (c.symm z), X j (c.symm z)] =
        T (c.symm z) ![chartFrame q z i, chartFrame q z j]
      rw [hXChart i z hz, hXChart j z hz]
    change (fderiv ℝ (fun z => σ (c.symm z)) x) (chartVector q (X l) x) = _ at hScalar
    rw [hNear.fderiv_eq, (hXRead l).eq_of_nhds] at hScalar
    calc
      mvfderiv (𝓡 4) σ q (X l q) =
          ((mfderiv (𝓡 4) 𝓘(ℝ,ℝ) σ q) (X l q) : ℝ) := rfl
      _ = _ := hScalar.symm
  let Y : Fin 3 → VectorField (n := 4) (M := P) := ![X l, X i, X j]
  have hY (k : Fin 3) : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p, Y k p⟩ : TangentBundle (𝓡 4) P)) q := by
    fin_cases k
    · exact scalar_coordinate_field_smooth G q (b l)
    · exact scalar_coordinate_field_smooth G q (b i)
    · exact scalar_coordinate_field_smooth G q (b j)
  have hStep := covariantStep_eq_firstTensor ℝ g D T hT q Y hY
  have hYValue : (fun k => Y k q) = ![chartFrame q x l, chartFrame q x i, chartFrame q x j] := by
    funext k
    fin_cases k
    · exact hXCenter l
    · exact hXCenter i
    · exact hXCenter j
  rw [hYValue] at hStep
  let t : Fin 2 → VectorField (n := 4) (M := P) := fun k => Y k.succ
  let Lc₀ := leviCivitaFormula g (X i) (X l)
  let Lc₁ := leviCivitaFormula g (X j) (X l)
  have hTail (p : P) : (fun k => t k p) = ![X i p, X j p] := by
    funext k
    fin_cases k <;> rfl
  have hUpdated₀ : (fun k => Function.update t 0 Lc₀ k q) = ![Lc₀ q, X j q] := by
    funext k
    fin_cases k <;> simp [t, Y]
  have hUpdated₁ : (fun k => Function.update t 1 Lc₁ k q) = ![X i q, Lc₁ q] := by
    funext k
    fin_cases k <;> simp [t, Y]
  have hStepValue : covariantStep ℝ g D 2 (fun Y p => T p (fun k => Y k p)) Y q =
      mvfderiv (𝓡 4) σ q (X l q) - (T q ![Lc₀ q,X j q] + T q ![X i q,Lc₁ q]) := by
    change D (fun p => T p (fun k => t k p)) q (X l q) -
      (∑ r : Fin 2, T q (fun k => Function.update t r (leviCivitaFormula g (t r) (Y 0)) k q)) = _
    rw [Fin.sum_univ_two]
    change D (fun p => T p (fun k => t k p)) q (X l q) -
      (T q (fun k => Function.update t 0 Lc₀ k q) + T q (fun k => Function.update t 1 Lc₁ k q)) = _
    simp only [hTail, hUpdated₀, hUpdated₁]
    rfl
  have hAtCenter (s t : Fin 4) :
      T q ![chartFrame q x s, chartFrame q x t] = U x s t :=
    (congrArg (fun p : P => T p ![chartFrame q x s, chartFrame q x t]) hBack).symm
  let Left := (T q).toContinuousLinearMap ![0, X j q] (0 : Fin 2)
  let Right := (T q).toContinuousLinearMap ![X i q, 0] (1 : Fin 2)
  have hLeft (w : TangentSpace (𝓡 4) q) : Left w = T q ![w,X j q] := by
    change T q (Function.update ![0, X j q] 0 w) = _
    apply congrArg (T q)
    funext k
    fin_cases k <;> simp
  have hRight (w : TangentSpace (𝓡 4) q) : Right w = T q ![X i q,w] := by
    change T q (Function.update ![X i q, 0] 1 w) = _
    apply congrArg (T q)
    funext k
    fin_cases k <;> simp
  have hLower₀ : T q ![Lc₀ q, X j q] = ∑ k : Fin 4, Γ k i • U x k j := by
    calc
      _ = Left (Lc₀ q) := (hLeft _).symm
      _ = Left (∑ k : Fin 4, Γ k i • chartFrame q x k) := congrArg Left (hLC i)
      _ = ∑ k : Fin 4, Left (Γ k i • chartFrame q x k) := map_sum Left _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        refine (map_smul Left _ _).trans (congrArg (Γ k i • ·) ((hLeft _).trans ?_))
        rw [hXCenter j]
        exact hAtCenter k j
  have hLower₁ : T q ![X i q, Lc₁ q] = ∑ k : Fin 4, Γ k j • U x i k := by
    calc
      _ = Right (Lc₁ q) := (hRight _).symm
      _ = Right (∑ k : Fin 4, Γ k j • chartFrame q x k) := congrArg Right (hLC j)
      _ = ∑ k : Fin 4, Right (Γ k j • chartFrame q x k) := map_sum Right _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        refine (map_smul Right _ _).trans (congrArg (Γ k j • ·) ((hRight _).trans ?_))
        rw [hXCenter i]
        exact hAtCenter i k
  rw [← hStep, hStepValue, hσDerivative, hLower₀, hLower₁]
  rfl

private theorem scalar_alternating_swap {X : Type*} [TopologicalSpace X]
    [AddCommGroup X] [Module ℝ X] (β : X [⋀^Fin 2]→L[ℝ] ℝ) (v w : X) :
    β ![w,v] = -β ![v,w] := by
  have hSwap : (![v,w] : Fin 2 → X) ∘ Equiv.swap 0 1 = ![w,v] := by
    funext i
    fin_cases i <;> rfl
  rw [← hSwap]
  exact β.map_swap (v := ![v,w]) (i := 0) (j := 1) (by decide)

private theorem scalar_alternate_of_alternating {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (β : X [⋀^Fin 2]→L[ℝ] ℝ) :
    alternateForm β.toContinuousMultilinearMap = β := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [← pair_vector v]
  change alternateTensorCLM β.toContinuousMultilinearMap ![v 0,v 1] = _
  rw [alternateTensor_value, swap_pair_value]
  change (1/2 : ℝ) * (β ![v 0,v 1] - β ![v 1,v 0]) = β ![v 0,v 1]
  rw [scalar_alternating_swap β (v 0) (v 1)]
  ring

private theorem scalar_hodge_projection_fixes_form {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G)
      (β : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      ASDGeometry.hodgeAt G g q β = β →
      hodgeProjectionAt g q β.toContinuousMultilinearMap = β.toContinuousMultilinearMap := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q β hβ
  rw [hodgeProjectionAt_value, scalar_alternate_of_alternating, hβ]
  apply ContinuousMultilinearMap.ext
  intro v
  change (1/2 : ℝ) * (β v + β v) = β v
  ring

private theorem scalar_fixed_projection_form {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (q : ASDGeometry.Complement G)
      (R : TangentSpace (𝓡 4) q [×2]→L[ℝ] ℝ),
      hodgeProjectionAt g q R = R →
      ∃ β : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ,
        β.toContinuousMultilinearMap = R ∧ ASDGeometry.hodgeAt G g q β = β := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro q R hR
  let α := alternateForm R
  let β := (1/2 : ℝ) • (α + ASDGeometry.hodgeAt G g q α)
  have hβ : β.toContinuousMultilinearMap = R := (hodgeProjectionAt_value g q R).symm.trans hR
  have hAlt : α = β :=
    (congrArg alternateForm hβ.symm).trans (scalar_alternate_of_alternating β)
  refine ⟨β, hβ, ?_⟩
  apply ContinuousAlternatingMap.ext
  intro v
  have hf := congrArg (fun a : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ => a v) hAlt
  change α v = (1/2 : ℝ) * (α v + ASDGeometry.hodgeAt G g q α v) at hf
  rw [← hAlt]
  linarith only [hf]

private theorem scalar_first_jet_tail_fixed {K : Representative} {d : ImmersedDisk K}
    {G : Completion.Geometry d} (g : ASDGeometry.Metric G) :
    letI := G.ambientCharts; letI := G.ambientManifold
    ∀ (β : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      let T := fun q => (β q).toContinuousMultilinearMap
      ∀ (hT : SmoothTensor ℝ T), (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        let D := trivialNativeCovariantDerivative (M := ASDGeometry.Complement G) (𝓡 4) ℝ
        let R := (firstTensor ℝ g D T hT q).curryLeft v
        hodgeProjectionAt g q R = R := by
  classical
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro β T hT hβ q
  let P := ASDGeometry.Complement G
  let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
  let c := extChartAt (𝓡 4) q
  let x := c q
  have hq : q ∈ c.source := mem_extChartAt_source q
  have hx : x ∈ c.target := c.map_source hq
  have hBack : c.symm x = q := c.left_inv hq
  let U (z : Model 4) (i j : Fin 4) := T (c.symm z) ![chartFrame q z i, chartFrame q z j]
  let s : ℝ := if 0 < ASDGeometry.orientationForm G (c.symm x) (chartFrame q x) then 1 else -1
  let A := chartMetric g q
  let ρ (z : Model 4) := s * Real.sqrt (A z).det
  let L (i j : Fin 4) := chartPairProject (ρ x) (A x)⁻¹ i j
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let Γ (l k i : Fin 4) := christoffel g q x k l i
  let δU (l i j : Fin 4) := fderiv ℝ (fun z => U z i j) x (b l)
  let W (l i j : Fin 4) := δU l i j - tailConnection (Γ l) (U x) i j
  have hDiff (i j : Fin 4) : DifferentiableAt ℝ (fun z => U z i j) x := by
    have hs := scalar_chart_pair_smooth G T hT q i j
    exact ((hs x hx).contDiffAt ((isOpen_extChartAt_target q).mem_nhds hx)).differentiableAt (by simp)
  have hGerm (i j : Fin 4) :
      (fun z => U z i j) =ᶠ[𝓝 x] (fun z => chartPairProject (ρ z) (A z)⁻¹ i j (U z)) := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hx,
      chartOrientation_sign_eventually G q x hx] with z hz hSign
    change (if 0 < ASDGeometry.orientationForm G (c.symm z) (chartFrame q z)
      then (1 : ℝ) else -1) = s at hSign
    have hh : hodgeProjectionAt g (c.symm z) (T (c.symm z))
        ![chartFrame q z i, chartFrame q z j] =
      chartPairProject
        ((if 0 < ASDGeometry.orientationForm G (c.symm z) (chartFrame q z)
          then (1 : ℝ) else -1) * Real.sqrt (A z).det) (A z)⁻¹ i j (U z) :=
      chartPairProject_native_read g q z hz (T (c.symm z)) (ContinuousLinearMap.id ℝ ℝ) i j
    rw [scalar_hodge_projection_fixes_form g (c.symm z) (β (c.symm z)) (hβ (c.symm z)), hSign] at hh
    exact hh
  have hFixedValue : (fun i j => L i j (U x)) = U x := by
    funext i j
    exact (hGerm i j).eq_of_nhds.symm
  have hFixedJet (l i j : Fin 4) : W l i j = L i j (W l) := by
    let path (t : ℝ) := x + t • b l
    have hp : HasDerivAt path (b l) 0 := by
      simpa only [path, one_smul, id_eq] using
        (((hasDerivAt_id (0 : ℝ)).smul_const (b l)).const_add x)
    have hOrig : HasDerivAt (fun t => U (path t) i j) (δU l i j) 0 := by
      have hf : HasFDerivAt (fun z => U z i j) (fderiv ℝ (fun z => U z i j) x) (path 0) := by
        simpa [path] using (hDiff i j).hasFDerivAt
      exact hf.comp_hasDerivAt 0 hp
    have hEqPath : (fun t => U (path t) i j) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => chartPairProject (ρ (path t)) (A (path t))⁻¹ i j (U (path t))) := by
      apply Filter.EventuallyEq.comp_tendsto (hGerm i j)
      simpa [path] using hp.continuousAt.tendsto
    have hCalc := chartPairProject_line_rule g q x hx l s U hDiff i j
    have hv := hOrig.unique (hCalc.congr_of_eventuallyEq hEqPath)
    change δU l i j =
      tailConnection (Γ l) (fun a b => L a b (U x)) i j + L i j (W l) at hv
    rw [hFixedValue] at hv
    change δU l i j - tailConnection (Γ l) (U x) i j = L i j (W l)
    linarith only [hv]
  let J := firstTensor ℝ g D T hT q
  have hChartJet (l i j : Fin 4) :
      J.curryLeft (chartFrame q x l) ![chartFrame q x i, chartFrame q x j] = W l i j := by
    rw [ContinuousMultilinearMap.curryLeft_apply]
    have hArgs : Fin.cons (chartFrame q x l) ![chartFrame q x i, chartFrame q x j] =
        ![chartFrame q x l, chartFrame q x i, chartFrame q x j] := by
      funext k
      fin_cases k <;> rfl
    rw [hArgs]
    exact scalar_first_chart_row g T hT q l i j
  have hInv : (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) c.symm x).IsInvertible := by
    simpa only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] using
      isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 4) (x := q) hx
  obtain ⟨E, hE⟩ := hInv
  let B := b.toBasis.map E.toLinearEquiv
  have hB (i : Fin 4) : B i = chartFrame q x i :=
    DFunLike.congr_fun hE ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (b i))
  have hPerDirection (l : Fin 4) :
      hodgeProjectionAt g q (J.curryLeft (chartFrame q x l)) =
        J.curryLeft (chartFrame q x l) := by
    let R := J.curryLeft (chartFrame q x l)
    change hodgeProjectionAt g q R = R
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ => B)
    intro k
    change hodgeProjectionAt g q R (fun j => B (k j)) = R (fun j => B (k j))
    rw [← pair_vector (fun j => B (k j))]
    simp only [hB]
    let i := k 0
    let j := k 1
    have hNative : hodgeProjectionAt g (c.symm x) R ![chartFrame q x i, chartFrame q x j] =
        L i j (fun a b => R ![chartFrame q x a, chartFrame q x b]) :=
      chartPairProject_native_read g q x hx R (ContinuousLinearMap.id ℝ ℝ) i j
    have hNativeCenter : hodgeProjectionAt g q R ![chartFrame q x i, chartFrame q x j] =
        L i j (fun a b => R ![chartFrame q x a, chartFrame q x b]) :=
      (congrArg (fun p : P => hodgeProjectionAt g p R ![chartFrame q x i, chartFrame q x j])
        hBack).symm.trans hNative
    have hRows : (fun a b => R ![chartFrame q x a, chartFrame q x b]) = W l :=
      funext fun a => funext (hChartJet l a)
    calc
      hodgeProjectionAt g q R ![chartFrame q x i, chartFrame q x j] =
          L i j (fun a b => R ![chartFrame q x a, chartFrame q x b]) := hNativeCenter
      _ = L i j (W l) := congrArg (L i j) hRows
      _ = W l i j := (hFixedJet l i j).symm
      _ = R ![chartFrame q x i, chartFrame q x j] := (hChartJet l i j).symm
  have hFull : ((hodgeProjectionAt g q).comp J.curryLeft).toLinearMap = J.curryLeft.toLinearMap := by
    apply B.ext
    intro l
    change hodgeProjectionAt g q (J.curryLeft (B l)) = J.curryLeft (B l)
    rw [hB l]
    exact hPerDirection l
  intro v
  exact DFunLike.congr_fun hFull v

/-- The original smooth self-dual scalar two-form has its literal signed
product-end codifferential rows in the actual native metric frame. -/
theorem the_same_scalar_self_dual_end_jet_has_its_actual_codifferential_rows :
    ExpectedWholeB2349.{u} := by
  classical
  intro K disk n omega S hGeom G P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g D β T hT hβ side p ht hp q e σ J aDt yJet rot div δ
  let F := firstTensor ℝ g D T hT q
  let R (k : Fin 4) := F.curryLeft (e k)
  have hFixed (k : Fin 4) : hodgeProjectionAt g q (R k) = R k :=
    scalar_first_jet_tail_fixed g β hT hβ q (e k)
  choose βJet hβJet hβSelf using fun k => scalar_fixed_projection_form g q (R k) (hFixed k)
  have hValue := firstTensor_full_value ℝ g D T hT q
  have hJetRead (k i j : Fin 4) : βJet k ![e i, e j] = J k i j := by
    change (βJet k).toContinuousMultilinearMap ![e i,e j] = _
    rw [hβJet k]
    change F.curryLeft (e k) ![e i,e j] = _
    rw [ContinuousMultilinearMap.curryLeft_apply]
    have hArgs : Fin.cons (e k) ![e i,e j] = ![e k,e i,e j] := by
      funext t
      fin_cases t <;> rfl
    rw [hArgs]
    exact congrFun hValue ![e k,e i,e j]
  have hSigned :=
    OriginalScalarSelfDualEndHasItsActualSignedProductRows.the_same_scalar_self_dual_end_has_its_actual_signed_product_rows
      S hGeom side p ht hp
  have hSign : (if 0 < ASDGeometry.orientationForm G q e then (1 : ℝ) else -1) = σ := hSigned.1
  have hn : 0 < (n : ℝ) := by exact_mod_cast hGeom.metric.1
  have hPhysical :=
    OriginalASDMeasuredPRO002ActualEndHodgeRows.same_actual_end_metric_frame_has_its_physical_signed_hodge_rows
      S hGeom hn side p ht hp 1
  have hSkew (k i j : Fin 4) : J k j i = -J k i j := by
    rw [← hJetRead k j i, ← hJetRead k i j]
    exact scalar_alternating_swap (βJet k) (e i) (e j)
  have hPair (k : Fin 4) (l : Fin 6) :
      J k (ASDGeometry.pairFirst l) (ASDGeometry.pairSecond l) =
        σ * J k (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l))
          (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l)) := by
    have h := hPhysical.2.2 (F := ℝ) (βJet k) l
    change ASDGeometry.hodgeAt G g q (βJet k) ![e (ASDGeometry.pairFirst l),
        e (ASDGeometry.pairSecond l)] =
      (if 0 < ASDGeometry.orientationForm G q e then (1 : ℝ) else -1) •
        βJet k ![e (ASDGeometry.pairFirst (ASDGeometry.complementaryPair l)),
          e (ASDGeometry.pairSecond (ASDGeometry.complementaryPair l))] at h
    rw [hβSelf k, hSign, smul_eq_mul, hJetRead, hJetRead] at h
    exact h
  have hOriginalRows := hSigned.2 (β q) (hβ q)
  exact ⟨hSkew, hPair, hOriginalRows.2.2.2.2.2 J hSkew hPair⟩

end KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows
