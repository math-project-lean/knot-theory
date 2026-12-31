import KnotHolonomy.ProofExecution20261113.OriginalEachFixedActualNormalizedGaugeHasAllFourStrongOrdersAtTheSamePhysicalCenter
import KnotHolonomy.ProofExecution20261113.OriginalSelectedWindowsKeepTheSameSmoothReferenceAndAllTheirOrderedConnectionSlots
import KnotHolonomy.ProofExecution20261113.TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000

open Set Filter Function MeasureTheory Manifold Bundle
open Module hiding Flat
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalASDRegularSourcePRO002HigherOrdinaryTwelveCoordinates (FullRead Colors)
open OriginalASDRegularSourcePRO002HigherFixedReadWeakJets (E4 Flat OrderedWeakJets)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (ClosedBall)
open OriginalRegularAndBranchedGermsTransportTheSamePhysicalRowsAndAllSectionValues (SameOriginalChartRows)
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open scoped Matrix Matrix.Norms.Elementwise BoundedContinuousFunction Classical
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open OriginalEachFixedActualNormalizedGaugeHasAllFourStrongOrdersAtTheSamePhysicalCenter
open OriginalSelectedWindowsKeepTheSameSmoothReferenceAndAllTheirOrderedConnectionSlots
open TheOrderedQuaternionEntriesRecoverTheOriginalSpecialUnitaryGroupAndItsLieAlgebra

namespace KnotHolonomy.ProofExecution20261113.OriginalOrderedReadingsRecoverEveryFixedGaugeAndItsActualConnectionSlots

universe u

/-- A local representative may be spliced to the original row outside the
closed quarter-ball when invoking the slot theorem on the half-ball. The
function in the target equation is left unchanged. -/
private theorem extension_on_the_larger_ball
    (A f : ℕ → Fin 4 → E4 → V) :
    let W := Metric.ball (0 : E4) (1/2)
    let Q := Metric.closedBall (0 : E4) (1/4)
    (∀ n, (∀ j, ContinuousOn (f n j) Q) ∧
      (∀ᵐ z ∂(Flat Q), ∀ j, f n j z = A n j z)) →
    ∃ g : ℕ → Fin 4 → E4 → V, ∀ n, (∀ j, ContinuousOn (g n j) Q) ∧
      (∀ z ∈ Q, ∀ j, g n j z = f n j z) ∧
      (∀ᵐ z ∂(Flat W), ∀ j, g n j z = A n j z) := by
  intro W Q hf
  let g := fun n j (z : E4) => if z ∈ Q then f n j z else A n j z
  have he : ∀ n, ∀ z ∈ Q, ∀ j, g n j z = f n j z :=
    fun _ _ hz _ => ite_eq_left hz
  refine ⟨g, ?_⟩
  intro n
  refine ⟨fun j => ((hf n).1 j).congr (fun z hz => he n z hz j), he n, ?_⟩
  have hh : ∀ᵐ z ∂(volume : Measure E4), z ∈ Q → ∀ j, f n j z = A n j z :=
    (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mp (hf n).2
  change ∀ᵐ z ∂(volume : Measure E4).restrict W, ∀ j, g n j z = A n j z
  filter_upwards [ae_restrict_of_ae hh] with z hz
  intro j
  by_cases h : z ∈ Q
  · exact (he n z h j).trans (hz h j)
  · exact ite_eq_right h

/-- Recover the fixed-gauge hypothesis needed in the strong extraction
from the slots of the very same measured inputs at the original order. -/
private theorem the_actual_fixed_gauge_for_every_center_sample :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let e := S4StereographicMetric.basis
    let Q := Metric.closedBall (0 : E4) (1/4)
    S.GeometryConditions → 0 < ν → S.order = 4 →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → E4 → V)
      (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4),
      let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
        t • ∑ k : Fin 4, (L (e j)).ofLp k • A n k (α z)
      SameOriginalChartRows S x i R A →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      let K₀ := Metric.closedBall (0 : E4) (1/8)
      let O := Metric.ball (0 : E4) (1/8)
      ∀ (s : ℕ → ℕ) (F₀ : ℕ → Fin 4 → E4 → V)
        (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (u₀ : ℕ → E4 → SU2),
        (∀ n, (∀ j, ContinuousOn (F₀ n j) Q) ∧
          (∀ᵐ z ∂(Flat Q), ∀ j, F₀ n j z = A₀ n j z)) →
        (∀ n, ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
          ∀ z, ∀ hz : z ∈ O, ∀ j,
            fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
              (u₀ n z : Matrix2) * matrixRead (F₀ (s n) j z) -
                matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) *
                  (u₀ n z : Matrix2)) →
      ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
        (∀ q : Quaternion ℝ,
          ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
          ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
          ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
        (∀ A : Matrix2, φ A =
          (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
      let Z := fun j n (z : E4) => if hz : z ∈ K₀ then W n j ⟨z,hz⟩ else 0
      let C := fun j n z => φ (matrixRead (Z j n z))
      let Y := fun n z => φ (u₀ n z : Matrix2)
      let Aq := fun n j z => φ (matrixRead (F₀ (s n) j z))
      ∀ T : Set E4, T ⊆ O →
        (∀ y ∈ T, ∀ j, StrongReadAt 3 y (C j)) →
        (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ z => ρ (Y n z))) ∧
        (∀ n j z, ρ (Aq n j z) = matrixRead (F₀ (s n) j z)) := by
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I Cchart χ ctr e Q hG hν horder x i R A L t α A₀ hrows ht hα hball
    K₀ O s F₀ W u₀ hF hu ρ φ hρ hφ Z C Y Aq T hT hc
  obtain ⟨_, _, _, _, _, _, _, hlie, hsu⟩ :=
    the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ φ hρ hφ
  have hmatrix : ∀ v : V, ρ (φ (matrixRead v)) = matrixRead v :=
    fun v => (hlie _ (AdjointModelIdentification.modelMatrix_mem_su2 v)).1
  refine ⟨?_, fun n j z => hmatrix (F₀ (s n) j z)⟩
  obtain ⟨r, hr, hslots⟩ :=
    each_chosen_affine_window_has_one_smooth_reference_and_the_actual_continuous_read_for_every_original_sample
      S hG hν x i R A L t α hrows ht hα hball
  obtain ⟨g, hg⟩ := extension_on_the_larger_ball A₀ F₀ hF
  let Ω := Metric.ball (0 : E4) (1/2)
  let basis := stdOrthonormalBasis ℝ V
  have hjet : ∀ n, (∀ j, ContinuousOn (g (s n) j) Q) ∧
      ∃ J : List (Fin 4) → Lp (FullRead 1) 2 (Flat Ω),
        OrderedWeakJets Ω (S.order - 1) J ∧
        ∀ᵐ z ∂(Flat Ω), ∀ j (c : Fin Colors),
          (J [] z).ofLp (![j], c) = basis.repr (g (s n) j z - r j z) c := by
    intro n
    obtain ⟨J, hw, hz⟩ := (hslots (s n)).1
    refine ⟨(hg (s n)).1, J, hw, ?_⟩
    filter_upwards [hz, (hg (s n)).2.2] with z h₀ he
    intro j c
    rw [he j]
    exact h₀ j c
  let b := fun j n z => matrixRead (Z j n z)
  let U := fun n z => (u₀ n z : Matrix2)
  have hK : O ⊆ Q := (Metric.ball_subset_ball (by norm_num : (1/8 : ℝ) ≤ 1/4)).trans
    Metric.ball_subset_closedBall
  have h1 : O ⊆ Metric.ball (0 : E4) 1 := Metric.ball_subset_ball (by norm_num : (1/8 : ℝ) ≤ 1)
  have hd : ∀ n, ∀ z ∈ O, ∀ j,
      fderiv ℝ (U n) z (EuclideanSpace.single j (1 : ℝ)) =
        U n z * matrixRead (g (s n) j z) - b j n z * U n z := by
    intro n z hz j
    have hb : Z j n z = W n j ⟨z,Metric.ball_subset_closedBall hz⟩ :=
      dite_eq_left (Metric.ball_subset_closedBall hz)
    rw [(hg (s n)).2.1 z (hK hz) j]
    change fderiv ℝ (U n) z (EuclideanSpace.single j (1 : ℝ)) =
      U n z * matrixRead (F₀ (s n) j z) - matrixRead (Z j n z) * U n z
    rw [hb]
    exact (hu n).2 z hz j
  have hk : 3 ≤ S.order - 1 := by omega
  intro n y hy
  obtain ⟨he, _, lin, _⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 y (h1 (hT hy))
  have hb : ∀ j, StrongReadAt 3 y (b j) := by
    intro j
    exact he _ (b j) (lin ρ (C j) (hc y hy j))
      (Eventually.of_forall fun z m => hmatrix (Z j m z))
  have hh :=
    the_actual_native_reference_slots_and_strong_color_germs_recover_four_orders_of_each_fixed_gauge
      (S.order - 1) hk y (hT hy) r (g ∘ s) b U hr hjet hb (fun n => (hu n).1) hd n
  have hs : (fun z => ρ (Y n z)) = U n := funext fun z => (hsu (u₀ n z)).1
  have hseq : (fun (_ : ℕ) z => ρ (Y n z)) = (fun _ => U n) :=
    funext fun _ => hs
  rw [hseq]
  exact hh.1


/-- The entries determine the two real-linear maps, including the
orientation of the imaginary and conjugate rows. -/
private theorem ordered_readings_unique (ρ ρ' : Quaternion ℝ →L[ℝ] Matrix2)
    (ψ ψ' : Matrix2 →L[ℝ] Quaternion ℝ)
    (hr : ∀ q : Quaternion ℝ,
      ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0))
    (hr' : ∀ q : Quaternion ℝ,
      ρ' q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
      ρ' q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
      ρ' q 1 0 = -star (ρ' q 0 1) ∧ ρ' q 1 1 = star (ρ' q 0 0))
    (hψ : ∀ A : Matrix2, ψ A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ))
    (hψ' : ∀ A : Matrix2, ψ' A =
      (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) :
    ρ = ρ' ∧ ψ = ψ' := by
  constructor
  · apply ContinuousLinearMap.ext
    intro q
    obtain ⟨ha,hb,hc,hd⟩ := hr q
    obtain ⟨ha',hb',hc',hd'⟩ := hr' q
    ext i j : 1
    fin_cases i <;> fin_cases j
    · exact ha.trans ha'.symm
    · exact hb.trans hb'.symm
    · exact hc.trans ((congrArg (fun z : ℂ => -star z) (hb.trans hb'.symm)).trans hc'.symm)
    · exact hd.trans ((congrArg (fun z : ℂ => star z) (ha.trans ha'.symm)).trans hd'.symm)
  · exact ContinuousLinearMap.ext (fun A => (hψ A).trans (hψ' A).symm)

theorem ordered_readings_recover_every_fixed_gauge_and_its_actual_connection_slots :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let e := S4StereographicMetric.basis
    let Q := Metric.closedBall (0 : E4) (1/4)
    S.GeometryConditions → 0 < ν → S.order = 4 →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → E4 → V)
      (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4),
      let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
        t • ∑ k : Fin 4, (L (e j)).ofLp k • A n k (α z)
      SameOriginalChartRows S x i R A →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      let K₀ := Metric.closedBall (0 : E4) (1/8)
      let O := Metric.ball (0 : E4) (1/8)
      ∀ (s : ℕ → ℕ) (F₀ : ℕ → Fin 4 → E4 → V)
        (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (u₀ : ℕ → E4 → SU2),
        (∀ n, (∀ j, ContinuousOn (F₀ n j) Q) ∧
          (∀ᵐ z ∂(Flat Q), ∀ j, F₀ n j z = A₀ n j z)) →
        (∀ n, ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
          ∀ z, ∀ hz : z ∈ O, ∀ j,
            fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
              (u₀ n z : Matrix2) * matrixRead (F₀ (s n) j z) -
                matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) *
                  (u₀ n z : Matrix2)) →
      ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
        (∀ q : Quaternion ℝ,
          ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
          ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
          ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
        (∀ A : Matrix2, φ A =
          (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
      ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
        (∀ q : Quaternion ℝ,
          ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
          ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
          ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
        (∀ A : Matrix2, ψ₀ A =
          (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
      let Z := fun j n (z : E4) => if hz : z ∈ K₀ then W n j ⟨z,hz⟩ else 0
      let C := fun j n z => φ (matrixRead (Z j n z))
      let Y := fun n z => φ (u₀ n z : Matrix2)
      let Aq := fun n j z => φ (matrixRead (F₀ (s n) j z))
      ∀ T : Set E4, T ⊆ O →
        (∀ y ∈ T, ∀ j, StrongReadAt 3 y (C j)) →
        ρ = ρ₀ ∧ φ = ψ₀ ∧
        (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ z => ρ (Y n z))) ∧
        (∀ n j z, ρ (Aq n j z) = matrixRead (F₀ (s n) j z)) ∧
        (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ z => ρ₀ (Y n z))) ∧
        (∀ n j z, ρ₀ (Aq n j z) = matrixRead (F₀ (s n) j z)) ∧
        (∀ n z, ρ₀ (Y n z) = (u₀ n z : Matrix2)) ∧
        (∀ n j, ∀ᵐ z ∂(Flat Q), ρ₀ (Aq n j z) = matrixRead (A₀ (s n) j z)) ∧
        (∀ n, ContDiffOn ℝ 1 (fun z => ρ₀ (Y n z)) O ∧
          ∀ z, ∀ hz : z ∈ O, ∀ j,
            fderiv ℝ (fun y => ρ₀ (Y n y)) z (e j) =
              ρ₀ (Y n z) * ρ₀ (Aq n j z) -
                matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) *
                  ρ₀ (Y n z)) := by
  intro K disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P I Cchart χ ctr e Q hG hν horder x i R A L t α A₀ hrows ht hα hball
    K₀ O s F₀ W u₀ hF hu ρ φ hρ hφ ρ₀ ψ₀ hρ₀ hψ₀ Z C Y Aq T hT hc
  obtain ⟨hr, hp⟩ := ordered_readings_unique ρ ρ₀ φ ψ₀ hρ hρ₀ hφ hψ₀
  obtain ⟨hstrong, hslot⟩ := the_actual_fixed_gauge_for_every_center_sample
    S hG hν horder x i R A L t α hrows ht hα hball s F₀ W u₀ hF hu ρ φ hρ hφ T hT hc
  refine ⟨hr, hp, hstrong, hslot, ?_⟩
  subst ρ₀
  obtain ⟨_, _, _, _, _, _, _, _, hsu⟩ :=
    the_ordered_quaternion_entries_are_faithful_multiplicative_and_recover_both_original_matrix_carriers
      ρ φ hρ hφ
  have hY : ∀ n z, ρ (Y n z) = (u₀ n z : Matrix2) :=
    fun n z => (hsu (u₀ n z)).1
  refine ⟨hstrong, hslot, hY, ?_, ?_⟩
  · intro n j
    filter_upwards [(hF (s n)).2] with z hz
    exact (hslot n j z).trans (congrArg matrixRead (hz j))
  · intro n
    have hfun : (fun y => ρ (Y n y)) = (fun y => (u₀ n y : Matrix2)) :=
      funext (hY n)
    constructor
    · rw [hfun]
      exact (hu n).1
    · intro z hz j
      rw [hfun, hY n z, hslot n j z]
      exact (hu n).2 z hz j

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let e := S4StereographicMetric.basis
    let Q := Metric.closedBall (0 : E4) (1/4)
    S.GeometryConditions → 0 < ν → S.order = 4 →
    ∀ (x : ℕ → S.Configuration) (i : I) (R : ℝ) (A : ℕ → Fin 4 → E4 → V)
      (L : E4 ≃L[ℝ] E4) (t : ℝ) (α : E4 ≃ₜ E4),
      let A₀ := fun (n : ℕ) (j : Fin 4) (z : E4) =>
        t • ∑ k : Fin 4, (L (e j)).ofLp k • A n k (α z)
      SameOriginalChartRows S x i R A →
      0 < t → (∀ z, α z = L (L.symm (ctr i) + t • z)) →
      α '' ClosedBall ⊆ Metric.ball (ctr i) R →
      let K₀ := Metric.closedBall (0 : E4) (1/8)
      let O := Metric.ball (0 : E4) (1/8)
      ∀ (s : ℕ → ℕ) (F₀ : ℕ → Fin 4 → E4 → V)
        (W : ℕ → Fin 4 → (↥K₀ →ᵇ V)) (u₀ : ℕ → E4 → SU2),
        (∀ n, (∀ j, ContinuousOn (F₀ n j) Q) ∧
          (∀ᵐ z ∂(Flat Q), ∀ j, F₀ n j z = A₀ n j z)) →
        (∀ n, ContDiffOn ℝ 1 (fun z => (u₀ n z : Matrix2)) O ∧
          ∀ z, ∀ hz : z ∈ O, ∀ j,
            fderiv ℝ (fun y => (u₀ n y : Matrix2)) z (e j) =
              (u₀ n z : Matrix2) * matrixRead (F₀ (s n) j z) -
                matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) *
                  (u₀ n z : Matrix2)) →
      ∀ (ρ : Quaternion ℝ →L[ℝ] Matrix2) (φ : Matrix2 →L[ℝ] Quaternion ℝ),
        (∀ q : Quaternion ℝ,
          ρ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
          ρ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
          ρ q 1 0 = -star (ρ q 0 1) ∧ ρ q 1 1 = star (ρ q 0 0)) →
        (∀ A : Matrix2, φ A =
          (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
      ∀ (ρ₀ : Quaternion ℝ →L[ℝ] Matrix2) (ψ₀ : Matrix2 →L[ℝ] Quaternion ℝ),
        (∀ q : Quaternion ℝ,
          ρ₀ q 0 0 = (q.re : ℂ) + (q.imI : ℂ) * Complex.I ∧
          ρ₀ q 0 1 = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I ∧
          ρ₀ q 1 0 = -star (ρ₀ q 0 1) ∧ ρ₀ q 1 1 = star (ρ₀ q 0 0)) →
        (∀ A : Matrix2, ψ₀ A =
          (⟨(A 0 0).re, (A 0 0).im, (A 0 1).re, (A 0 1).im⟩ : Quaternion ℝ)) →
      let Z := fun j n (z : E4) => if hz : z ∈ K₀ then W n j ⟨z,hz⟩ else 0
      let C := fun j n z => φ (matrixRead (Z j n z))
      let Y := fun n z => φ (u₀ n z : Matrix2)
      let Aq := fun n j z => φ (matrixRead (F₀ (s n) j z))
      ∀ T : Set E4, T ⊆ O →
        (∀ y ∈ T, ∀ j, StrongReadAt 3 y (C j)) →
        ρ = ρ₀ ∧ φ = ψ₀ ∧
        (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ z => ρ (Y n z))) ∧
        (∀ n j z, ρ (Aq n j z) = matrixRead (F₀ (s n) j z)) ∧
        (∀ n, ∀ y ∈ T, StrongWithRowsAt 3 y (fun _ z => ρ₀ (Y n z))) ∧
        (∀ n j z, ρ₀ (Aq n j z) = matrixRead (F₀ (s n) j z)) ∧
        (∀ n z, ρ₀ (Y n z) = (u₀ n z : Matrix2)) ∧
        (∀ n j, ∀ᵐ z ∂(Flat Q), ρ₀ (Aq n j z) = matrixRead (A₀ (s n) j z)) ∧
        (∀ n, ContDiffOn ℝ 1 (fun z => ρ₀ (Y n z)) O ∧
          ∀ z, ∀ hz : z ∈ O, ∀ j,
            fderiv ℝ (fun y => ρ₀ (Y n y)) z (e j) =
              ρ₀ (Y n z) * ρ₀ (Aq n j z) -
                matrixRead (W n j ⟨z,Metric.ball_subset_closedBall hz⟩) *
                  ρ₀ (Y n z)) := ordered_readings_recover_every_fixed_gauge_and_its_actual_connection_slots.{u}

end KnotHolonomy.ProofExecution20261113.OriginalOrderedReadingsRecoverEveryFixedGaugeAndItsActualConnectionSlots
