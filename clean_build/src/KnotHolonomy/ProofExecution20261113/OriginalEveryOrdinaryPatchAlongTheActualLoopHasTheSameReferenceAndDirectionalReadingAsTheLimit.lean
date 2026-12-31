import KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryWindowReadsTheSameNativeDerivativeAndTheDenseConfigurationValuesTogether
import KnotHolonomy.ProofExecution20261113.OriginalTheGenuineLoopRowsAreUniformInTheConfigurationAndCarryTheirOwnReference

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction


open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.ManifoldConnections
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket)
open OriginalTheDenseCoreDeterminesTheUniformReadingAlongEveryMovingLoopVelocity OriginalTheNormalizedLoopFrameReadsTheTrueReferenceDerivativeAndEveryCoreInTheSameCoordinates OriginalTheSameContinuousReadingsActOnActualVelocitiesAndRecoverEverySmoothCorePointwise
set_option maxHeartbeats 66000000
set_option maxRecDepth 61000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency.types false
open OriginalEveryOrdinaryWindowReadsTheSameNativeDerivativeAndTheDenseConfigurationValuesTogether OriginalTheGenuineLoopRowsAreUniformInTheConfigurationAndCarryTheirOwnReference
open private coordinate_velocity same_fiber_reading from KnotHolonomy.ProofExecution20261113.OriginalTheGenuineLoopRowsAreUniformInTheConfigurationAndCarryTheirOwnReference
set_option maxHeartbeats 94000000
set_option maxRecDepth 62000

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryPatchAlongTheActualLoopHasTheSameReferenceAndDirectionalReadingAsTheLimit

universe u

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

/-- The tangent supplied by the ordinary derivative is the tangent of
the original curve, transported along the left inverse identity. -/
private theorem ordinary_velocity
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    [IsManifold (𝓡 4) ∞ M]
    (a : M) (γ : ℝ → M) (t : ℝ) (v : Model 4)
    (hc : ContinuousAt γ t)
    (hs : γ t ∈ (extChartAt (𝓡 4) a).source)
    (hv : HasDerivAt (fun s => extChartAt (𝓡 4) a (γ s)) v t) :
    let χ := extChartAt (𝓡 4) a
    let z := χ (γ t)
    mfderiv 𝓘(ℝ, Model 4) (𝓡 4) χ.symm z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) =
      tangentSpaceCast (𝓡 4) (γ t) (χ.symm z) (realCurveTangent (𝓡 4) γ t) := by
  intro χ z
  have hframe : (∑ j : Fin 4, v j • chartFrame a z j) =
      tangentSpaceCast (𝓡 4) (γ t) (χ.symm z) (realCurveTangent (𝓡 4) γ t) :=
    coordinate_velocity a γ t v hc hs hv
  have hb := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  simp only [EuclideanSpace.basisFun_repr] at hb
  have hm := congrArg (fun b =>
    (mfderiv 𝓘(ℝ, Model 4) (𝓡 4) χ.symm z)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm b)) hb
  simp only [map_sum, map_smul] at hm
  exact hm.symm.trans hframe

/-- Move the normalized formula as a whole. This keeps the evaluation
point of the section, the tangent and the base of the covariant derivative
in the same fiber throughout the transport. -/
private theorem normalized_at_inverse_point
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S) :
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let U := normalizedActualAdjointFrame E X.frameChart
    ∀ (p q : P S) (_hp : p = q)
      (w : TangentSpace (𝓡 4) p) (u : TangentSpace (𝓡 4) q),
      w = tangentSpaceCast (𝓡 4) q p u →
      ∀ r : V,
        (∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
          let s := fun b => U b (Y b)
          ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ s q ∧
          mvfderiv (𝓡 4) s q u + bracket r (s q) =
            U q (S.nativeAdjoint.val Y q u)) →
        ∀ Y : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y →
          let s := fun b => U b (Y b)
          ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ s p ∧
          mvfderiv (𝓡 4) s p w + bracket r (s p) =
            U p (S.nativeAdjoint.val Y p w) := by
  intro E J U p q hp w u hw r hr
  subst p
  have he : w = u := hw
  subst w
  exact hr

/-- Pull the ordinary continuous reading back to its fiber and then
apply the normalized frame. Its values on the actual smooth core
determine this composite on the entire configuration space. -/
private theorem unique_direction_in_normalized_frame
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S) :
    letI := S.completion.ambientCharts
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    let U := normalizedActualAdjointFrame E X.frameChart
    ∀ (a p q : P S) (_hp : p = q),
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      p ∈ T.baseSet →
      ∀ (w : TangentSpace (𝓡 4) p) (u : TangentSpace (𝓡 4) q),
        w = tangentSpaceCast (𝓡 4) q p u →
        ∀ d F : S.Configuration → V,
          Continuous d →
          (∀ A : ActualCore S,
            d (actualCoreOf S A) = T.continuousLinearMapAt ℝ p (A.val.val p ![w])) →
          (∀ g : S.Configuration → V, Continuous g →
            (∀ A : ActualCore S, g (actualCoreOf S A) =
              U q (A.val.val q ![u])) → g = F) →
          ∀ x : S.Configuration, F x = U p (T.symm p (d x)) := by
  let := S.completion.ambientCharts
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  intro U a p q hp T hbase w u hw d F hd hcore huniq
  let g := fun x => U p (T.symmL ℝ p (d x))
  have hg : Continuous g :=
    (U p).continuous.comp ((T.symmL ℝ p).continuous.comp hd)
  have hread (A : ActualCore S) :
      g (actualCoreOf S A) = U q (A.val.val q ![u]) := by
    change U p (T.symmL ℝ p (d (actualCoreOf S A))) = _
    rw [hcore A, T.symmL_continuousLinearMapAt (R := ℝ) hbase]
    exact same_fiber_reading S X A p q hp w u hw
  have he : g = F := huniq g hg hread
  intro x
  calc
    F x = g x := congrFun he.symm x
    _ = U p (T.symm p (d x)) :=
      congrArg (U p) (T.symmL_apply (R := ℝ) hbase (d x))

/-- Restriction uses a single open set for every row and every sample.
The exceptional set is already common before taking the preimage. -/
private theorem restrict_to_frame
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
    (a : M) (O : Set M) (hO : IsOpen O) (ha : a ∈ O)
    (D W : Set (Model 4))
    (A B : ℕ → Fin 4 → Model 4 → V) :
    let χ := extChartAt (𝓡 4) a
    IsOpen D → χ a ∈ D → D ⊆ W → W ⊆ χ.target →
    (∀ n j, ContinuousOn (B n j) D) →
    (∀ᵐ z ∂(volume : Measure (Model 4)).restrict D, ∀ n j, A n j z = B n j z) →
    ∃ H : Set (Model 4),
      IsOpen H ∧ χ a ∈ H ∧ H ⊆ D ∧ MapsTo χ.symm H O ∧
      (∀ n j, ContinuousOn (B n j) H) ∧
      (∀ᵐ z ∂(volume : Measure (Model 4)).restrict H, ∀ n j, A n j z = B n j z) := by
  intro χ hD hc hDW htarget hB he
  let H := D ∩ (χ.symm ⁻¹' O)
  have hcont : ContinuousOn χ.symm D :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).mono (hDW.trans htarget)
  have hopen : IsOpen H :=
    hcont.isOpen_inter_preimage hD hO
  have hsource : a ∈ χ.source := mem_extChartAt_source a
  have hinv : χ.symm (χ a) ∈ O := by
    rw [χ.left_inv hsource]
    exact ha
  have hHD : H ⊆ D := inter_subset_left
  have hmap : MapsTo χ.symm H O := fun _ hz => hz.2
  refine ⟨H, hopen, ⟨hc, hinv⟩, hHD, hmap, ?_, ?_⟩
  · intro n j
    exact (hB n j).mono hHD
  · exact ae_restrict_of_ae_restrict_of_subset hHD he

/-- Compare the two section formulas at one parameter. The reference
in the normalized formula is prescribed, as is the matrix function.
Only the ordinary reference and its perturbation are assembled here. -/
private theorem compare_at_parameter
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S) :
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let U := normalizedActualAdjointFrame E X.frameChart
    ∀ (a : P S) (γ : ℝ → P S) (t : ℝ) (v : Model 4),
      let χ := extChartAt (𝓡 4) a
      let T := trivializationAt V (ASDAdjoint.Fiber E) a
      let q := γ t
      let u := realCurveTangent (𝓡 4) γ t
      let z := χ q
      let w := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) χ.symm z
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
      ContinuousAt γ t → q ∈ χ.source →
      HasDerivAt (fun s => χ (γ s)) v t →
      χ.symm z ∈ T.baseSet →
      ∀ (x : ℕ → S.Configuration) (r : Fin 4 → Model 4 → V)
        (f : S.Configuration → Model 4 → Fin 4 → V)
        (r₁ : V) (F : S.Configuration → V),
        let d := fun b => ∑ j : Fin 4, v j • f b z j
        let B := fun n j b => r j b + f (x n) b j
        let r₀ := ∑ k : Fin 4, v k • r k z
        (∀ Y₀ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y₀ →
          let s := fun b => U b (Y₀ b)
          ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ s q ∧
          mvfderiv (𝓡 4) s q u + bracket r₁ (s q) =
            U q (S.nativeAdjoint.val Y₀ q u)) →
        (∀ g : S.Configuration → V, Continuous g →
          (∀ A : ActualCore S, g (actualCoreOf S A) =
            U q (A.val.val q ![u])) → g = F) →
        Continuous d →
        (∀ A : ActualCore S, d (actualCoreOf S A) =
          T.continuousLinearMapAt ℝ (χ.symm z) (A.val.val (χ.symm z) ![w])) →
        (∀ n, (∑ k : Fin 4, v k • B n k z) = r₀ + d (x n)) ∧
        (∀ Y₀ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y₀ →
          let s := fun b => U b (Y₀ b)
          ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ s (χ.symm z) ∧
          mvfderiv (𝓡 4) s (χ.symm z) w + bracket r₁ (s (χ.symm z)) =
            U (χ.symm z) (S.nativeAdjoint.val Y₀ (χ.symm z) w)) ∧
        ∀ n, ASDAdjoint.modelMatrix (r₁ + F (x n)) =
          ASDAdjoint.modelMatrix
            (r₁ + U (χ.symm z) (T.symm (χ.symm z) (d (x n)))) := by
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro U a γ t v χ T q u z w hc hs hv hbase x r f r₁ F d B r₀ hr huniq hd hcore
  have hp : χ.symm z = q := χ.left_inv hs
  have hw : w = tangentSpaceCast (𝓡 4) q (χ.symm z) u :=
    ordinary_velocity a γ t v hc hs hv
  have hnorm :=
    normalized_at_inverse_point S X (χ.symm z) q hp w u hw r₁ hr
  have hagree :=
    unique_direction_in_normalized_frame S X a (χ.symm z) q hp hbase
      w u hw d F hd hcore huniq
  refine ⟨?_, hnorm, ?_⟩
  · intro n
    change (∑ k : Fin 4, v k • (r k z + f (x n) z k)) =
      (∑ k : Fin 4, v k • r k z) + ∑ k : Fin 4, v k • f (x n) z k
    simp only [smul_add, Finset.sum_add_distrib]
  · intro n
    exact congrArg (fun b => ASDAdjoint.modelMatrix (r₁ + b)) (hagree (x n))

theorem the_unique_physical_loop_limit_and_the_genuine_cut_columns_agree_with_the_ordinary_section_derivative_on_each_patch :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S),
    letI := S.completion.ambientT2
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let I₀ := Icc (0 : ℝ) 1
    let Y := ↥(tsupport X.ζ) × Fin X.arity × ↥I₀
    let τ := fun y : Y => y.2.2.val
    let c := extChartAt (𝓡 4) X.baseChart
    let γ := fun (y : Y) s => X.Q y.2.1 (c y.1.val, s)
    let q := fun y => γ y (τ y)
    let u := fun (y : Y) => realCurveTangent (𝓡 4) (γ y) (τ y)
    let U := normalizedActualAdjointFrame E X.frameChart
    letI : MeasurableSpace (P S) := borel _
    let b₀ := ASDDomains.coefficientBasis
    S.GeometryConditions →
    ∀ (x : ℕ → S.Configuration) (p : ℕ → ActualCore S) (A : ℕ → ASDConfiguration.SmoothSU2Connection E),
      (∀ n, (A n).val.val = coreConnection S (p n)) →
      Tendsto (fun n => dist (actualCoreOf S (p n)) (x n)) atTop (𝓝 0) →
      ∃ L P₀ : ℕ → Y → Matrix2,
        (∀ n y, ∀ χ : P S → ℝ,
          (∀ k, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ k)) →
          χ =ᶠ[𝓝 (q y)] (fun _ => 1) →
          cutColumnMatrix E X.frameChart χ (A n) (q y) (u y) = L n y) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ y, ‖L n y - P₀ n y‖ < ε) ∧
        ∀ (a : P S) (R : ℝ) (A' : ℕ → Fin 4 → Model 4 → V),
          let χ := extChartAt (𝓡 4) a
          let T := trivializationAt V (ASDAdjoint.Fiber E) a
          let W := χ.target ∩ (χ.symm ⁻¹' T.baseSet)
          let phys := fun n h => ASDDomains.PhysicalRealization E J S.atlas S.metricData.metric
            S.measure S.reference.val.val S.nativeAdjoint 1 (S.order - 1) (fun _ => 1) (x n) h
          a ∈ complementFrameDomain E X.frameChart →
          0 < R → Metric.closedBall (χ a) R ⊆ W →
          (∃ (r : Fin 4 → Model 4 → V) (h : ℕ → ASDAdjoint.CovariantTensor E 1),
            (∀ n, phys n (h n)) ∧ (∀ j, ContDiffOn ℝ ∞ (r j) W) ∧
            (∀ z ∈ W, ∀ j (k l : Fin ASDDomains.coefficientDimension),
              b₀.repr (bracket (r j z) (b₀ l)) k =
                CovariantWeakSobolev.connectionCoefficient V S.nativeAdjoint.val b₀ a j k l z) ∧
            A' = fun n j z => r j z +
              ∑ l, CovariantWeakSobolev.tensorCoefficient V b₀ (h n) a ![j] l z • b₀ l) →
          ∃ (D : Set (Model 4)) (B : ℕ → Fin 4 → Model 4 → V),
            IsOpen D ∧ χ a ∈ D ∧ D ⊆ W ∧ MapsTo χ.symm D (complementFrameDomain E X.frameChart) ∧
            (∀ n j, ContinuousOn (B n j) D) ∧
            (∀ᵐ z ∂(volume : Measure (Model 4)).restrict D, ∀ n j, A' n j z = B n j z) ∧
            ∀ y : Y, q y ∈ χ.source → χ (q y) ∈ D → ∀ v : Model 4,
              HasDerivAt (fun s => χ (γ y s)) v (τ y) →
              let z := χ (q y)
              let w := mfderiv 𝓘(ℝ, Model 4) (𝓡 4) χ.symm z
                ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)
              ∃ (r₀ r₁ : V) (d : ℕ → V),
                (∀ n, (∑ k : Fin 4, v k • B n k z) = r₀ + d n) ∧
                (∀ Y₀ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y₀ →
                  let s := fun t => T.continuousLinearMapAt ℝ (χ.symm t) (Y₀ (χ.symm t))
                  DifferentiableAt ℝ s z ∧ fderiv ℝ s z v + bracket r₀ (s z) =
                    T.continuousLinearMapAt ℝ (χ.symm z) (S.nativeAdjoint.val Y₀ (χ.symm z) w)) ∧
                (∀ Y₀ : ASDAdjoint.Section E, ASDAdjoint.SmoothSection E J Y₀ →
                  let s := fun t => U t (Y₀ t)
                  ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ s (χ.symm z) ∧
                  mvfderiv (𝓡 4) s (χ.symm z) w + bracket r₁ (s (χ.symm z)) =
                    U (χ.symm z) (S.nativeAdjoint.val Y₀ (χ.symm z) w)) ∧
                ∀ n, P₀ n y = ASDAdjoint.modelMatrix
                  (r₁ + U (χ.symm z) (T.symm (χ.symm z) (d n))) := by
  classical
  intro Knot disk ν omega S X
  let := S.completion.ambientT2
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E J
  let := J.fiberBundle
  let := J.vectorBundle
  let := J.smoothBundle
  intro I₀ Y τ c γ q u U
  let ms : MeasurableSpace (P S) := borel _
  intro b₀ hgeom x p A hA hx

  -- Fix these functions before the ordinary center and its rows are chosen.
  obtain ⟨r₁, F, href, hUnique, hcut⟩ :=
    the_actual_approximating_cut_columns_converge_to_the_unique_velocity_readings_with_the_same_native_reference
      S X hgeom
  obtain ⟨L, hL, hlimit⟩ := hcut x p A hA hx
  let P₀ := fun n y => ASDAdjoint.modelMatrix (r₁ y + F y (x n))
  refine ⟨L, P₀, hL, hlimit, ?_⟩

  -- Use the given physical representatives in the ordinary chart.
  intro a R A' χ T W phys ha hR hW hrep
  obtain ⟨r, h, hphys, hr, hentry, hrows⟩ := hrep
  obtain ⟨D, f, hopen, hc, hball, hcont, heq, hread⟩ :=
    a_single_ordinary_patch_recovers_the_native_reference_derivative_and_the_actual_directional_configuration_values
      S hgeom a R hR hW x A' r h hphys hr hentry hrows
  let B := fun n j b => r j b + f (x n) b j
  have hDW : D ⊆ W :=
    hball.trans (Metric.ball_subset_closedBall.trans hW)
  have htarget : W ⊆ χ.target := inter_subset_left
  let O := complementFrameDomain E X.frameChart
  have hO : IsOpen O := complementFrameDomain_open E X.frameChart
  obtain ⟨H, hH, hcenter, hHD, hmap, hB, hAE⟩ :=
    restrict_to_frame a O hO ha D W A' B hopen hc hDW htarget hcont heq
  refine ⟨H, B, hH, hcenter, hHD.trans hDW, hmap, hB, hAE, ?_⟩

  -- On a loop slice, the section and every physical configuration
  -- use the same point and velocity in the inverse chart.
  intro y hs hz v hv z w
  have hzD : z ∈ D := hHD hz
  have hbase : χ.symm z ∈ T.baseSet := (hDW hzD).2
  have hγ : Continuous (γ y) :=
    (X.smoothSlices y.2.1 (c y.1.val)).continuous
  let d := fun b => ∑ j : Fin 4, v j • f b z j
  let r₀ := ∑ k : Fin 4, v k • r k z
  obtain ⟨hordinary, hd, hcore⟩ := hread z hzD v
  obtain ⟨hsum, hnormalized, hmatrix⟩ :=
    compare_at_parameter S X a (γ y) (τ y) v
      hγ.continuousAt hs hv hbase x r f (r₁ y) (F y)
      (href y).2 (hUnique y).2.2 hd hcore
  exact ⟨r₀, r₁ y, (fun n => d (x n)), hsum, hordinary, hnormalized, hmatrix⟩

end KnotHolonomy.ProofExecution20261113.OriginalEveryOrdinaryPatchAlongTheActualLoopHasTheSameReferenceAndDirectionalReadingAsTheLimit
