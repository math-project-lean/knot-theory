import KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualTimeAndSpatialDerivativesAreTheirActualProductRows
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

noncomputable section

open Set Filter Function Topology Manifold Matrix Bundle
open scoped Manifold ContDiff BigOperators Matrix
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113.OriginalChristoffelRowsKeepTheirActualCoordinateAndProductFormulas
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 8192

namespace KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualPulledRowsHaveTheirActualMixedTimeDerivative

universe u

set_option linter.unusedVariables false in
def ExpectedWholeB2370 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {n : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk n omega), S.GeometryConditions →
    ∀ hn : (n : ℝ) ≠ 0,
      let G := S.completion
      let P := ASDGeometry.Complement G
      letI := G.ambientCharts
      letI := G.ambientManifold
      let End := UnitS3 × Completion.PositiveTime
      let spatial : Model 4 → Model 3 := fun z => WithLp.toLp 2
        (fun i : Fin 3 => z i.succ)
      let g := S.metricData.metric
      let D := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ
      ∀ (β : (q : P) → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
      let T := fun q => (β q).toContinuousMultilinearMap
      CovariantSobolev.SmoothTensor ℝ T →
      (∀ q, ASDGeometry.hodgeAt G g q (β q) = β q) →
      ∀ (side : Bool) (p : End) (_ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
        let q := ASDGeometry.endPoint G side p hp
        let b := ASDGeometry.endBoundaryPoint G side p hp
        let Kb := ASDGeometry.endKnot (K := K) side
        let s := extChartAt (𝓡 3) b
        let e := extChartAt (𝓡 4) q
        let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
        let gB := BoundaryConeMetric.metric Kb (n : ℝ) hn
        let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
        let a3 := EuclideanSpace.basisFun (Fin 3) ℝ
        let parameter : Model 4 → End := fun z =>
          ((s.symm (spatial z)).val, if h : 0 < z 0 then ⟨z 0,h⟩ else p.2)
        ∃ F : End → P,
          F p = q ∧
          (∀ᶠ z in 𝓝 p,
            ∃ hz : ASDGeometry.openEndMap (d := disk) side z ∉ range (Completion.surfaceMap disk),
              F z = ASDGeometry.endPoint G side z hz) ∧
          let coord := e ∘ F ∘ parameter
          let J : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z r i =>
            fderiv ℝ coord z (a4 i) r
          let h := fun y => CovariantSobolev.chartMetric gB b y
          let Gprod := fun z => timeSpaceBlock 1 (h (spatial z))
          let dG := fun k i j : Fin 4 => fderiv ℝ (fun z => Gprod z i j) x (a4 k)
          let dh := fun k i j : Fin 3 => fderiv ℝ (fun z => h z i j) (spatial x) (a3 k)
          coord x = e q ∧ ContDiffAt ℝ ∞ coord x ∧ IsUnit (J x).det ∧
          let B := fun (y : Model 4) (i j : Fin 4) =>
            T (e.symm y) ![chartFrame q y i,chartFrame q y j]
          let pull := fun (z : Model 4) (i j : Fin 4) =>
            ∑ r : Fin 4, ∑ t : Fin 4, J z r i * J z t j * B (coord z) r t
          let a := fun (z : Model 4) (j : Fin 3) => pull z 0 j.succ
          (∀ᶠ z in 𝓝 x,
            ∃ hz : ASDGeometry.openEndMap (d := disk) side (parameter z) ∉
                range (Completion.surfaceMap disk),
              ∀ j : Fin 3,
                let qz := ASDGeometry.endPoint G side (parameter z) hz
                let vy := mfderiv 𝓘(ℝ,Model 3) (𝓡 3) (fun y => (s.symm y).val)
                  (spatial z) (a3 j)
                a z j = T qz ![
                  ASDGeometry.endVector G side (parameter z) hz (0,1),
                  ASDGeometry.endVector G side (parameter z) hz (vy,0)]) ∧
          let spatialColumns : Matrix (Fin 3) (Fin 3) ℝ := fun j i =>
            (show Model 3 from mfderiv (𝓡 3) 𝓘(ℝ,Model 3) s b
              (SphereIntegration.patchedConeFrame Kb (n : ℝ) 1 b i)) j
          let L := timeSpaceBlock 1 spatialColumns
          let V := fun i : Fin 4 => ∑ r : Fin 4, J x r i • chartFrame q (coord x) r
          let phys := OriginalASDRegularSourcePRO002NativeEndMetricFrame.actualEndMetricFrame S side p hp 1
          (∀ i : Fin 4, phys i = ∑ j : Fin 4, L j i • V j) ∧
          let H := fun out i j : Fin 3 => CovariantSobolev.christoffel gB b (spatial x) out i j
          let Dt := fun i : Fin 3 => ∑ j : Fin 3,
            spatialColumns j i * fderiv ℝ (fun z => a z j) x (a4 0)
          let Dy := fun k i : Fin 3 => ∑ j : Fin 3, ∑ l : Fin 3,
            spatialColumns j k * spatialColumns l i *
              (fderiv ℝ (fun z => a z l) x (a4 j.succ) -
                ∑ t : Fin 3, H t j l * a x t)
          let N := fun k i j : Fin 4 => CovariantSobolev.jetAt ℝ g D T 1 q ![phys k,phys i,phys j]
          (∀ i : Fin 3, N 0 0 i.succ = Dt i) ∧
          (∀ k i : Fin 3, N k.succ 0 i.succ = Dy k i) ∧
          let σ := ASDGeometry.endTimeSign side
          let rot : Fin 3 → ℝ := ![Dy 1 2 - Dy 2 1,Dy 2 0 - Dy 0 2,Dy 0 1 - Dy 1 0]
          let div := -(∑ i : Fin 3, Dy i i)
          let δ := fun i : Fin 4 => -(∑ j : Fin 4, N j j i)
          δ 0 = -div ∧
          (∀ i : Fin 3, δ i.succ = -(Dt i - σ * rot i)) ∧
          (∑ i : Fin 4, δ i ^ 2) =
            (∑ i : Fin 3, (Dt i - σ * rot i) ^ 2) + div ^ 2 ∧
          (∀ j : Fin 3, ContDiffAt ℝ ∞ (fun z => a z j) x) ∧
          let moveTime := fun t : ℝ => x + t • a4 0
          let DtCoef := fun (z : Model 4) (j : Fin 3) =>
            fderiv ℝ (fun w => a w j) z (a4 0)
          let timeRead := fun (A : Model 4 → Fin 3 → ℝ) (z : Model 4) (i : Fin 3) =>
            ∑ j : Fin 3, spatialColumns j i * A z j
          let spaceRead := fun (A : Model 4 → Fin 3 → ℝ) (z : Model 4) (k i : Fin 3) =>
            ∑ j : Fin 3, ∑ l : Fin 3, spatialColumns j k * spatialColumns l i *
              (fderiv ℝ (fun w => A w l) z (a4 j.succ) -
                ∑ t : Fin 3, H t j l * A z t)
          let curlRead := fun (A : Model 4 → Fin 3 → ℝ) (z : Model 4) =>
            ![spaceRead A z 1 2 - spaceRead A z 2 1,
              spaceRead A z 2 0 - spaceRead A z 0 2,
              spaceRead A z 0 1 - spaceRead A z 1 0]
          let divRead := fun (A : Model 4 → Fin 3 → ℝ) (z : Model 4) =>
            -(∑ i : Fin 3, spaceRead A z i i)
          (∀ t : ℝ, spatial (moveTime t) = spatial x ∧ (moveTime t) 0 = x 0 + t) ∧
          (∀ i : Fin 3,
            timeRead DtCoef x i = Dt i ∧
            HasDerivAt (fun t => timeRead a (moveTime t) i) (Dt i) 0) ∧
          (∀ k i : Fin 3,
            spaceRead a x k i = Dy k i ∧
            HasDerivAt (fun t => spaceRead a (moveTime t) k i) (spaceRead DtCoef x k i) 0) ∧
          (∀ i : Fin 3, curlRead a x i = rot i ∧
            HasDerivAt (fun t => curlRead a (moveTime t) i) (curlRead DtCoef x i) 0) ∧
          divRead a x = div ∧ HasDerivAt (fun t => divRead a (moveTime t)) (divRead DtCoef x) 0

open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualTimeAndSpatialDerivativesAreTheirActualProductRows

open private scalar_chart_pair_smooth
  from KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows
open private spatialRead timeRead spatialRead_axis_zero timeRead_axis_zero
  from KnotHolonomy.ProofExecution20261113.OriginalEndCoordinatesHaveTheirActualProductChristoffelRows

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 3000000

private theorem line_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using (((hasDerivAt_id' (x := (0 : ℝ))).smul_const v).const_add x)

private theorem smooth_along_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
  (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (line_hasDerivAt x v) (by simp)

private theorem mixed_along_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (v w : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) w)
      (fderiv ℝ (fun z => fderiv ℝ f z v) x w) 0 := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  let eval (u : E) := ContinuousLinearMap.apply ℝ ℝ u
  have hEval (u : E) : HasFDerivAt (fun z => fderiv ℝ f z u)
      ((eval u).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (eval u).hasFDerivAt.comp x hD.hasFDerivAt
  have hLine : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • v) w)
      (fderiv ℝ (fderiv ℝ f) x v w) 0 :=
    (hEval w).comp_hasDerivAt_of_eq (0 : ℝ) (line_hasDerivAt x v) (by simp)
  have hSym := hf.isSymmSndFDerivAt (by simp)
  have hOther : fderiv ℝ (fun z => fderiv ℝ f z v) x w = fderiv ℝ (fderiv ℝ f) x w v :=
    DFunLike.congr_fun (hEval v).fderiv w
  rw [hOther, ← hSym.eq v w]
  exact hLine

private theorem time_shift_coordinates (x : Model 4) (t : ℝ) :
    let spatial : Model 4 → Model 3 := fun z => WithLp.toLp 2 (fun i : Fin 3 => z i.succ)
    let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
    spatial (x + t • a4 0) = spatial x ∧ (x + t • a4 0) 0 = x 0 + t := by
  intro spatial a4
  change spatialRead (x + t • a4 0) = spatialRead x ∧
    timeRead (x + t • a4 0) = timeRead x + t
  have hs : spatialRead (a4 0) = 0 := spatialRead_axis_zero
  have ht : timeRead (a4 0) = 1 := timeRead_axis_zero
  constructor
  · rw [map_add, map_smul, hs, smul_zero, add_zero]
  · rw [map_add, map_smul, ht, smul_eq_mul, mul_one]

private theorem pulled_time_row_smooth
    (coord : Model 4 → Model 4) (B : Model 4 → Fin 4 → Fin 4 → ℝ) (x : Model 4)
    (hCoord : ContDiffAt ℝ ∞ coord x)
    (hB : ∀ r t : Fin 4, ContDiffAt ℝ ∞ (fun z => B z r t) (coord x))
    (j : Fin 3) :
    let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
    let J : Model 4 → Fin 4 → Fin 4 → ℝ := fun z r i => fderiv ℝ coord z (a4 i) r
    ContDiffAt ℝ ∞ (fun z => ∑ r : Fin 4, ∑ t : Fin 4, J z r 0 * J z t j.succ * B (coord z) r t) x := by
  intro a4 J
  have hF : ContDiffAt ℝ ∞ (fderiv ℝ coord) x := hCoord.fderiv_right (by simp)
  have hJ (r i : Fin 4) : ContDiffAt ℝ ∞ (fun z => J z r i) x := by
    let read : (Model 4 →L[ℝ] Model 4) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) r).comp (ContinuousLinearMap.apply ℝ (Model 4) (a4 i))
    exact read.contDiff.contDiffAt.comp x hF
  apply ContDiffAt.sum
  intro r _
  apply ContDiffAt.sum
  intro t _
  exact ((hJ r 0).mul (hJ t j.succ)).mul ((hB r t).comp x hCoord)

private theorem fixed_row_time_derivatives
    (a : Model 4 → Fin 3 → ℝ) (x : Model 4) (a4 : Fin 4 → Model 4)
    (columns : Matrix (Fin 3) (Fin 3) ℝ) (H : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (ha : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun z => a z j) x) :
    let moveTime := fun t : ℝ => x + t • a4 0
    let DtCoef := fun (z : Model 4) (j : Fin 3) => fderiv ℝ (fun w => a w j) z (a4 0)
    let timeRead := fun (A : Model 4 → Fin 3 → ℝ) (z : Model 4) (i : Fin 3) =>
      ∑ j : Fin 3, columns j i * A z j
    let spaceRead := fun (A : Model 4 → Fin 3 → ℝ) (z : Model 4) (k i : Fin 3) =>
      ∑ j : Fin 3, ∑ l : Fin 3, columns j k * columns l i *
        (fderiv ℝ (fun w => A w l) z (a4 j.succ) - ∑ t : Fin 3, H t j l * A z t)
    let curlRead := fun (A : Model 4 → Fin 3 → ℝ) (z : Model 4) =>
      ![spaceRead A z 1 2 - spaceRead A z 2 1, spaceRead A z 2 0 - spaceRead A z 0 2,
        spaceRead A z 0 1 - spaceRead A z 1 0]
    let divRead := fun (A : Model 4 → Fin 3 → ℝ) (z : Model 4) =>
      -(∑ i : Fin 3, spaceRead A z i i)
    (∀ i : Fin 3, HasDerivAt (fun t => timeRead a (moveTime t) i) (timeRead DtCoef x i) 0) ∧
    (∀ k i : Fin 3, HasDerivAt (fun t => spaceRead a (moveTime t) k i) (spaceRead DtCoef x k i) 0) ∧
    (∀ i : Fin 3, HasDerivAt (fun t => curlRead a (moveTime t) i) (curlRead DtCoef x i) 0) ∧
    HasDerivAt (fun t => divRead a (moveTime t)) (divRead DtCoef x) 0 := by
  intro moveTime DtCoef timeRead spaceRead curlRead divRead
  have ht (j : Fin 3) : HasDerivAt (fun t => a (moveTime t) j) (DtCoef x j) 0 :=
    smooth_along_line (ha j) (a4 0)
  have htime (i : Fin 3) :
      HasDerivAt (fun t => timeRead a (moveTime t) i) (timeRead DtCoef x i) 0 :=
    HasDerivAt.fun_sum (fun j _ => (ht j).const_mul (columns j i))
  have hmixed (j l : Fin 3) :
      HasDerivAt (fun t => fderiv ℝ (fun w => a w l) (moveTime t) (a4 j.succ))
        (fderiv ℝ (fun w => DtCoef w l) x (a4 j.succ)) 0 :=
    mixed_along_line (ha l) (a4 0) (a4 j.succ)
  have hspace (k i : Fin 3) :
      HasDerivAt (fun t => spaceRead a (moveTime t) k i) (spaceRead DtCoef x k i) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.fun_sum
    intro l _
    exact ((hmixed j l).sub
      (HasDerivAt.fun_sum (fun t _ => (ht t).const_mul (H t j l)))).const_mul (columns j k * columns l i)
  refine ⟨htime, hspace, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact (hspace 1 2).sub (hspace 2 1)
    · exact (hspace 2 0).sub (hspace 0 2)
    · exact (hspace 0 1).sub (hspace 1 0)
  · exact (HasDerivAt.fun_sum (fun i _ => hspace i i)).neg

/-- The same self-dual pullback rows have their mixed derivatives at the fixed spatial point. -/
theorem the_original_end_self_dual_pulled_rows_have_their_actual_mixed_time_derivative :
    ExpectedWholeB2370.{u} := by
  classical
  intro K disk n omega S hGeom hn
  dsimp only
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro β hT hβ side p ht hp
  obtain ⟨F, hFbase, hFnear, hBase, hCoord, hJac, hActual, hPhys, hNtime, hNspace,
    hZero, hSpatial, hEnergy⟩ :=
    the_original_end_self_dual_time_and_spatial_derivatives_are_their_actual_product_rows
      S hGeom hn β hT hβ side p ht hp
  refine ⟨F, hFbase, hFnear, hBase, hCoord, hJac, hActual, hPhys, hNtime, hNspace,
    hZero, hSpatial, hEnergy, ?_⟩
  let T := fun q => (β q).toContinuousMultilinearMap
  let q := ASDGeometry.endPoint G side p hp
  let Kb := ASDGeometry.endKnot (K := K) side
  let b : Complement Kb := ASDGeometry.endBoundaryPoint G side p hp
  let s := extChartAt (𝓡 3) b
  let e := extChartAt (𝓡 4) q
  let x : Model 4 := WithLp.toLp 2 (Fin.cons p.2.val (s b))
  let spatial : Model 4 → Model 3 := fun z => WithLp.toLp 2 (fun i : Fin 3 => z i.succ)
  let parameter : Model 4 → UnitS3 × Completion.PositiveTime := fun z =>
    ((s.symm (spatial z)).val, if h : 0 < z 0 then ⟨z 0,h⟩ else p.2)
  let gB := BoundaryConeMetric.metric Kb (n : ℝ) hn
  let coord := e ∘ F ∘ parameter
  let a4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let J : Model 4 → Matrix (Fin 4) (Fin 4) ℝ := fun z r i => fderiv ℝ coord z (a4 i) r
  let B := fun (y : Model 4) (i j : Fin 4) =>
    T (e.symm y) ![chartFrame q y i,chartFrame q y j]
  let a := fun (z : Model 4) (j : Fin 3) =>
    ∑ r : Fin 4, ∑ t : Fin 4, J z r 0 * J z t j.succ * B (coord z) r t
  let columns : Matrix (Fin 3) (Fin 3) ℝ := fun j i =>
    (show Model 3 from mfderiv (𝓡 3) 𝓘(ℝ,Model 3) s b
      (SphereIntegration.patchedConeFrame Kb (n : ℝ) 1 b i)) j
  let H := fun out i j : Fin 3 => CovariantSobolev.christoffel gB b (spatial x) out i j
  have hy : coord x ∈ e.target := by
    have hc : coord x = e q := hBase
    rw [hc]
    exact mem_extChartAt_target q
  have hB (r t : Fin 4) : ContDiffAt ℝ ∞ (fun z => B z r t) (coord x) := by
    have hs := scalar_chart_pair_smooth G T hT q r t
    exact (hs _ hy).contDiffAt ((isOpen_extChartAt_target (I := 𝓡 4) q).mem_nhds hy)
  have ha (j : Fin 3) : ContDiffAt ℝ ∞ (fun z => a z j) x :=
    pulled_time_row_smooth coord B x hCoord hB j
  obtain ⟨hDt, hDy, hCurl, hDiv⟩ := fixed_row_time_derivatives a x a4 columns H ha
  exact ⟨ha, time_shift_coordinates x, fun i => ⟨rfl, hDt i⟩,
    fun k i => ⟨rfl, hDy k i⟩, fun i => ⟨rfl, hCurl i⟩, rfl, hDiv⟩

end KnotHolonomy.ProofExecution20261113.OriginalEndSelfDualPulledRowsHaveTheirActualMixedTimeDerivative
