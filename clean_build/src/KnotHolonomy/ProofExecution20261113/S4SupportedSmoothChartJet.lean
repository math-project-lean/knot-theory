import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4TwistedStereographicCovariantDerivatives
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section

open scoped _root_.Topology

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4SupportedSmoothChartJet

open Set
open Function
open Filter
open Bundle
open Manifold
open Module
open Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
open KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
open KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
open KnotHolonomy.ProofExecution20261113.S4TwistedClifford
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open scoped BigOperators
open scoped Topology
open scoped Manifold
open scoped ContDiff
open scoped TensorProduct
open scoped InnerProductSpace
open scoped Matrix
open scoped Matrix.Norms.Elementwise
open scoped ComplexConjugate

universe u

private abbrev S4 := S4StereographicMetric.S4
private abbrev E4 := S4StereographicMetric.E4
private abbrev Column := Fin 2 × Fin 2
private abbrev Coordinates := EuclideanSpace ℂ Column
private abbrev CoefficientMap := Coordinates →L[ℂ] Coordinates

#eval IO.eprintln "NOT_PASS B395 BEGIN"

private theorem sphereMap_injective (c : Bool) :
    Function.Injective (sphereMap c) := by
  cases c
  · rw [← S4StereographicTransitionPositive.actual_chart_transition.1]
    have h : Function.LeftInverse RoundS4CyclicGeometry.chartZeroOPH
        RoundS4CyclicGeometry.chartZero := RoundS4CyclicGeometry.chartZero_inverse
    exact Function.LeftInverse.injective h
  · rw [← S4StereographicTransitionPositive.actual_chart_transition.2.1]
    have h : Function.LeftInverse RoundS4CyclicGeometry.chartInfinityOPH
        RoundS4CyclicGeometry.chartInfinity := RoundS4CyclicGeometry.chartInfinity_inverse
    exact Function.LeftInverse.injective h

private theorem not_mem_image_of_not_mem {K : Set E4} {c : Bool} {x : E4}
    (hx : x ∉ K) : sphereMap c x ∉ sphereMap c '' K := by
  rintro ⟨y, hy, hyx⟩
  exact hx ((sphereMap_injective c hyx) ▸ hy)

private theorem coordinates_zero {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (column : Column → V) :
    (WithLp.toLp 2 (fun j : Column => inner ℂ (column j) (0 : V)) : Coordinates) = 0 := by
  apply PiLp.ext
  intro j
  exact inner_zero_right (column j)

private theorem support_of_zero_outside {f : E4 → Coordinates} {K : Set E4}
    (h : ∀ x ∉ K, f x = 0) : Function.support f ⊆ K := by
  intro x hfx
  by_contra hx
  exact (Function.mem_support.mp hfx) (h x hx)

private theorem norm_bound_on_compact {V : Type*} [NormedAddCommGroup V]
    {f : E4 → V} (hf : Continuous f) (K : Set E4) (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖f x‖ ≤ M := by
  obtain ⟨p, _, hp⟩ :=
    (hK.insert (0 : E4)).exists_isMaxOn (Set.insert_nonempty _ _) hf.norm.continuousOn
  exact ⟨‖f p‖, norm_nonneg _, fun x hx => hp (Set.mem_insert_of_mem _ hx)⟩

set_option linter.style.haveILetI false in
private theorem memLp_of_supported {f : E4 → Coordinates} (hf : Continuous f)
    (K : Set E4) (hK : IsCompact K) (hout : ∀ x ∉ K, f x = 0) :
    MemLp f 2 (volume : Measure E4) := by
  obtain ⟨M, hM, hBound⟩ := norm_bound_on_compact hf K hK
  letI : IsFiniteMeasure ((volume : Measure E4).restrict K) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact hK.measure_lt_top⟩
  have ha := hf.aestronglyMeasurable (μ := (volume : Measure E4))
  have hLp : MemLp f 2 ((volume : Measure E4).restrict K) :=
    MemLp.of_bound ha.restrict M (Filter.Eventually.of_forall (fun x => by
      by_cases hx : x ∈ K
      · exact hBound x hx
      · simpa [hout x hx] using hM))
  rw [memLp_iff, ← eLpNorm_restrict_eq_of_support_subset ha (support_of_zero_outside hout)]
  exact hLp.eLpNorm_lt_top

private theorem smooth_if_zero_off_compact {f : E4 → Coordinates} {O K : Set E4}
    (hO : IsOpen O) (hK : IsCompact K) (hsub : K ⊆ O)
    (hf : ContDiffOn ℝ ∞ f O) (hout : ∀ x ∉ K, f x = 0) : ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.mpr (fun x => ?_)
  by_cases hx : x ∈ O
  · exact hf.contDiffAt (hO.mem_nhds hx)
  · have hgerm : f =ᶠ[𝓝 x] (fun _ : E4 => (0 : Coordinates)) := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun hxK => hx (hsub hxK))] with y hy
      exact hout y hy
    exact contDiffAt_const.congr_of_eventuallyEq hgerm

private theorem derivative_zero_off_compact {f : E4 → Coordinates} {K : Set E4}
    (hK : IsCompact K) (hout : ∀ x ∉ K, f x = 0) {x : E4} (hx : x ∉ K) :
    fderiv ℝ f x = 0 := by
  have hgerm : f =ᶠ[𝓝 x] (fun _ : E4 => (0 : Coordinates)) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hout y hy
  rw [hgerm.fderiv_eq, fderiv_const_apply]

#eval IO.eprintln "NOT_PASS B395 COMPACT_SUPPORT"

private def coordinateProjection (j : Column) : Coordinates →L[ℂ] ℂ :=
  PiLp.proj 2 (fun _ : Column => ℂ) j

private def columnOperator (j : Column) : Coordinates →L[ℂ] CoefficientMap :=
  ContinuousLinearMap.smulRightL ℂ Coordinates Coordinates (coordinateProjection j)

private def modelEvaluation : CoefficientMap →L[ℝ] Coordinates →L[ℝ] Coordinates :=
  (ContinuousLinearMap.apply ℂ Coordinates).flip.bilinearRestrictScalars ℝ

private theorem smooth_evaluation {F : E4 → CoefficientMap} {z : E4 → Coordinates}
    (hF : ContDiff ℝ ∞ F) (hz : ContDiff ℝ ∞ z) : ContDiff ℝ ∞ (fun x => F x (z x)) :=
  modelEvaluation.isBoundedBilinearMap.contDiff.comp (hF.prodMk hz)

private theorem supported_chart_coordinate_jet (O K : Set E4)
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (coeff : Fin 4 → Column → E4 → Coordinates)
    (hCoeff : ∀ i j, ContDiffOn ℝ ∞ (coeff i j) O) :
    ∃ (conn : Fin 4 → E4 → CoefficientMap) (M : ℝ), 0 ≤ M ∧
      (∀ i, Continuous (conn i)) ∧
      (∀ i x, x ∈ K → ‖conn i x‖ ≤ M) ∧
      (∀ i x, x ∈ K → ∀ z : Coordinates, conn i x z = ∑ j, z j • coeff i j x) ∧
      ∀ (z : E4 → Coordinates) (w : Fin 4 → E4 → Coordinates),
        ContDiffOn ℝ ∞ z O →
        (∀ x ∉ K, z x = 0) →
        (∀ i x, x ∉ K → w i x = 0) →
        (∀ i x, x ∈ O →
          w i x = fderiv ℝ z x (basis i) + ∑ j, z x j • coeff i j x) →
        ContDiff ℝ ∞ z ∧ Function.support z ⊆ K ∧ MemLp z 2 volume ∧
        (∀ i, ContDiff ℝ ∞ (w i) ∧ Function.support (w i) ⊆ K ∧ MemLp (w i) 2 volume) ∧
        (∀ i x, w i x = fderiv ℝ z x (basis i) + conn i x (z x)) := by
  obtain ⟨V, hV, hKV, hVO⟩ := hK.exists_isOpen_closure_subset (hO.mem_nhdsSet.mpr hKO)
  obtain ⟨cutoff, hSmooth, _, hSupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hV hK.isClosed hKV
  let ext (i : Fin 4) (j : Column) (x : E4) : Coordinates := cutoff x • coeff i j x
  have hExt (i : Fin 4) (j : Column) : ContDiff ℝ ∞ (ext i j) := by
    refine contDiff_iff_contDiffAt.mpr (fun x => ?_)
    by_cases hx : x ∈ O
    · exact hSmooth.contDiffAt.smul ((hCoeff i j).contDiffAt (hO.mem_nhds hx))
    · have hgerm : ext i j =ᶠ[𝓝 x] (fun _ : E4 => (0 : Coordinates)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (fun hv => hx (hVO hv))] with y hy
        have hy0 : cutoff y = 0 := Function.notMem_support.mp (fun hs => hy
          (subset_closure (hSupport ▸ hs)))
        simp [ext, hy0]
      exact contDiffAt_const.congr_of_eventuallyEq hgerm
  let conn (i : Fin 4) (x : E4) : CoefficientMap := ∑ j : Column, columnOperator j (ext i j x)
  have hConn (i : Fin 4) : ContDiff ℝ ∞ (conn i) := by
    apply ContDiff.sum
    intro j _
    exact ((columnOperator j).restrictScalars ℝ).contDiff.comp (hExt i j)
  have hEval (i : Fin 4) (x : E4) (hx : x ∈ K) (z : Coordinates) :
      conn i x z = ∑ j, z j • coeff i j x := by
    change (ContinuousLinearMap.apply ℂ Coordinates z)
      (∑ j : Column, columnOperator j (ext i j x)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change z j • (cutoff x • coeff i j x) = z j • coeff i j x
    rw [(hone x).mp hx, one_smul]
  have hB (i : Fin 4) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖conn i x‖ ≤ M :=
    norm_bound_on_compact (hConn i).continuous K hK
  choose bound hBoundNonneg hBound using hB
  let M := ∑ i : Fin 4, bound i
  refine ⟨conn, M, Finset.sum_nonneg (fun i _ => hBoundNonneg i),
    fun i => (hConn i).continuous, ?_, hEval, ?_⟩
  · intro i x hx
    exact (hBound i x hx).trans (Finset.single_le_sum
      (fun j _ => hBoundNonneg j) (Finset.mem_univ i))
  · intro z w hzOn hz0 hw0 hLocal
    have hz : ContDiff ℝ ∞ z := smooth_if_zero_off_compact hO hK hKO hzOn hz0
    have hFormula (i : Fin 4) (x : E4) :
        w i x = fderiv ℝ z x (basis i) + conn i x (z x) := by
      by_cases hx : x ∈ K
      · rw [hEval i x hx, hLocal i x (hKO hx)]
      · rw [hw0 i x hx, derivative_zero_off_compact hK hz0 hx, hz0 x hx]
        simp
    refine ⟨hz, support_of_zero_outside hz0, memLp_of_supported hz.continuous K hK hz0, ?_, hFormula⟩
    intro i
    have hD : ContDiff ℝ ∞ (fderiv ℝ z) := hz.fderiv_right (by simp)
    have hws : ContDiff ℝ ∞ (w i) := by
      rw [show w i = (fun x => fderiv ℝ z x (basis i) + conn i x (z x)) from funext (hFormula i)]
      exact (hD.clm_apply contDiff_const).add (smooth_evaluation (hConn i) hz)
    exact ⟨hws, support_of_zero_outside (hw0 i), memLp_of_supported hws.continuous K hK (hw0 i)⟩

#eval IO.eprintln "NOT_PASS B395 COMMON_COORDINATE_JET_END"

set_option linter.style.haveILetI false in
theorem plus_supported_smooth_chart_jet :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    ∀ (a b : S4) (c : Bool),
    let V := TwistedPlus E;
    let U := S4LocalTwistedCharts.plusBase E a b;
    let O := sphereMap c ⁻¹' U;
    let e := S4LocalTwistedCharts.plusChart a;
    let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A;
    let B := Fin 2 × Fin 2;
    let C := EuclideanSpace ℂ B;
    let column := fun (j : B) (p : S4) =>
      (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
    let coord := fun (p : S4) (z : V p) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (column j p) z) : C);
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
    let coeff := fun (i : Fin 4) (j : B) (x : E4) =>
      coord (sphereMap c x) (D (column j) (sphereMap c x) (Y i x));
    ∀ (K : Set E4), IsCompact K → K ⊆ O →
            ∃ (conn : Fin 4 → E4 → C →L[ℂ] C) (M : ℝ), 0 ≤ M ∧
              (∀ i, Continuous (conn i)) ∧
              (∀ i x, x ∈ K → ‖conn i x‖ ≤ M) ∧
              (∀ i x, x ∈ K → ∀ z : C, conn i x z = ∑ j : B, z j • coeff i j x) ∧
              ∀ (σ : (p : S4) → V p),
                ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                  (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) U →
                (∀ p : S4, p ∉ sphereMap c '' K →
                  σ p = 0 ∧ ∀ v : TangentSpace (𝓡 4) p, D σ p v = 0) →
                let z := fun x : E4 => coord (sphereMap c x) (σ (sphereMap c x));
                let w := fun (i : Fin 4) (x : E4) =>
                  coord (sphereMap c x) (D σ (sphereMap c x) (Y i x));
                ContDiff ℝ ∞ z ∧ Function.support z ⊆ K ∧
                  MeasureTheory.MemLp z 2 volume ∧
                  (∀ i, ContDiff ℝ ∞ (w i) ∧ Function.support (w i) ⊆ K ∧
                    MeasureTheory.MemLp (w i) 2 volume) ∧
                  (∀ i x, w i x = fderiv ℝ z x (basis i) + conn i x (z x)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric a b c
  dsimp only
  intro K hK hKO
  let U := S4LocalTwistedCharts.plusBase E a b
  let O := sphereMap c ⁻¹' U
  let D := S4TwistedCovariantDerivative.tensorConnectionPlus E A
  let column (j : Column) (p : S4) : TwistedPlus E p :=
    ((S4LocalTwistedCharts.plusChart a).symmL ℂ p
        (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p)
  let coord (p : S4) (v : TwistedPlus E p) : Coordinates :=
    WithLp.toLp 2 (fun j : Column => inner ℂ (column j p) v)
  let Y (i : Fin 4) (x : E4) := nativeTangent c x (basis i)
  let coeff (i : Fin 4) (j : Column) (x : E4) : Coordinates :=
    coord (sphereMap c x) (D (column j) (sphereMap c x) (Y i x))
  have hLaws :=
    S4TwistedStereographicCovariantDerivatives.twistedPlus_stereographic_covariant_derivative
      E A hA hC hMetric a b c
  have hO : IsOpen O :=
    (S4LocalTwistedCharts.plus_base_open E a b).preimage (sphereMap_smooth c ∞).continuous
  obtain ⟨conn, M, hM, hContinuous, hBound, hEval, hJet⟩ :=
    supported_chart_coordinate_jet O K hO hK hKO coeff hLaws.1
  refine ⟨conn, M, hM, hContinuous, hBound, hEval, ?_⟩
  intro σ hσ hOutside
  let z (x : E4) := coord (sphereMap c x) (σ (sphereMap c x))
  let w (i : Fin 4) (x : E4) := coord (sphereMap c x) (D σ (sphereMap c x) (Y i x))
  have hz0 (x : E4) (hx : x ∉ K) : z x = 0 := by
    change coord (sphereMap c x) (σ (sphereMap c x)) = 0
    rw [(hOutside _ (not_mem_image_of_not_mem hx)).1]
    exact coordinates_zero (fun j => column j (sphereMap c x))
  have hw0 (i : Fin 4) (x : E4) (hx : x ∉ K) : w i x = 0 := by
    change coord (sphereMap c x) (D σ (sphereMap c x) (Y i x)) = 0
    rw [(hOutside _ (not_mem_image_of_not_mem hx)).2 (Y i x)]
    exact coordinates_zero (fun j => column j (sphereMap c x))
  have hLocal := hLaws.2.2 σ hσ
  exact hJet z w hLocal.1 hz0 hw0 hLocal.2

#eval IO.eprintln "NOT_PASS B395 ACTUAL_PLUS_END"

set_option linter.style.haveILetI false in
theorem minus_supported_smooth_chart_jet :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4)
      (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
    (∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        A (fun q => f q • t q) q v = f q • A t q v + (mvfderiv (𝓡 4) f q v) • t q) →
    (∀ (s t : (q : S4) → E.Fiber q),
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (s q)) →
      ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDSectors.SU2Model)) ∞
        (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
      ∀ (q : S4) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun x : S4 => inner ℂ (s x) (t x)) q v =
          inner ℂ (A s q v) (t q) + inner ℂ (s q) (A t q v)) →
    ∀ (a b : S4) (c : Bool),
    let V := TwistedMinus E;
    let U := S4LocalTwistedCharts.minusBase E a b;
    let O := sphereMap c ⁻¹' U;
    let e := S4LocalTwistedCharts.minusChart a;
    let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A;
    let B := Fin 2 × Fin 2;
    let C := EuclideanSpace ℂ B;
    let column := fun (j : B) (p : S4) =>
      (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p);
    let coord := fun (p : S4) (z : V p) =>
      (WithLp.toLp 2 (fun j : B => inner ℂ (column j p) z) : C);
    let Y := fun (i : Fin 4) (x : E4) => nativeTangent c x (basis i);
    let coeff := fun (i : Fin 4) (j : B) (x : E4) =>
      coord (sphereMap c x) (D (column j) (sphereMap c x) (Y i x));
    ∀ (K : Set E4), IsCompact K → K ⊆ O →
            ∃ (conn : Fin 4 → E4 → C →L[ℂ] C) (M : ℝ), 0 ≤ M ∧
              (∀ i, Continuous (conn i)) ∧
              (∀ i x, x ∈ K → ‖conn i x‖ ≤ M) ∧
              (∀ i x, x ∈ K → ∀ z : C, conn i x z = ∑ j : B, z j • coeff i j x) ∧
              ∀ (σ : (p : S4) → V p),
                ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
                  (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) U →
                (∀ p : S4, p ∉ sphereMap c '' K →
                  σ p = 0 ∧ ∀ v : TangentSpace (𝓡 4) p, D σ p v = 0) →
                let z := fun x : E4 => coord (sphereMap c x) (σ (sphereMap c x));
                let w := fun (i : Fin 4) (x : E4) =>
                  coord (sphereMap c x) (D σ (sphereMap c x) (Y i x));
                ContDiff ℝ ∞ z ∧ Function.support z ⊆ K ∧
                  MeasureTheory.MemLp z 2 volume ∧
                  (∀ i, ContDiff ℝ ∞ (w i) ∧ Function.support (w i) ⊆ K ∧
                    MeasureTheory.MemLp (w i) 2 volume) ∧
                  (∀ i x, w i x = fderiv ℝ z x (basis i) + conn i x (z x)) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC hMetric a b c
  dsimp only
  intro K hK hKO
  let U := S4LocalTwistedCharts.minusBase E a b
  let O := sphereMap c ⁻¹' U
  let D := S4TwistedCovariantDerivative.tensorConnectionMinus E A
  let column (j : Column) (p : S4) : TwistedMinus E p :=
    ((S4LocalTwistedCharts.minusChart a).symmL ℂ p
        (EuclideanSpace.basisFun (Fin 2) ℂ j.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b j.2 p)
  let coord (p : S4) (v : TwistedMinus E p) : Coordinates :=
    WithLp.toLp 2 (fun j : Column => inner ℂ (column j p) v)
  let Y (i : Fin 4) (x : E4) := nativeTangent c x (basis i)
  let coeff (i : Fin 4) (j : Column) (x : E4) : Coordinates :=
    coord (sphereMap c x) (D (column j) (sphereMap c x) (Y i x))
  have hLaws :=
    S4TwistedStereographicCovariantDerivatives.twistedMinus_stereographic_covariant_derivative
      E A hA hC hMetric a b c
  have hO : IsOpen O :=
    (S4LocalTwistedCharts.minus_base_open E a b).preimage (sphereMap_smooth c ∞).continuous
  obtain ⟨conn, M, hM, hContinuous, hBound, hEval, hJet⟩ :=
    supported_chart_coordinate_jet O K hO hK hKO coeff hLaws.1
  refine ⟨conn, M, hM, hContinuous, hBound, hEval, ?_⟩
  intro σ hσ hOutside
  let z (x : E4) := coord (sphereMap c x) (σ (sphereMap c x))
  let w (i : Fin 4) (x : E4) := coord (sphereMap c x) (D σ (sphereMap c x) (Y i x))
  have hz0 (x : E4) (hx : x ∉ K) : z x = 0 := by
    change coord (sphereMap c x) (σ (sphereMap c x)) = 0
    rw [(hOutside _ (not_mem_image_of_not_mem hx)).1]
    exact coordinates_zero (fun j => column j (sphereMap c x))
  have hw0 (i : Fin 4) (x : E4) (hx : x ∉ K) : w i x = 0 := by
    change coord (sphereMap c x) (D σ (sphereMap c x) (Y i x)) = 0
    rw [(hOutside _ (not_mem_image_of_not_mem hx)).2 (Y i x)]
    exact coordinates_zero (fun j => column j (sphereMap c x))
  have hLocal := hLaws.2.2 σ hσ
  exact hJet z w hLocal.1 hz0 hw0 hLocal.2

#eval IO.eprintln "NOT_PASS B395 SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SupportedSmoothChartJet
