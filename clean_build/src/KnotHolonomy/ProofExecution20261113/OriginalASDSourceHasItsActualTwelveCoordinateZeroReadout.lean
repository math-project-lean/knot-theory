import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

noncomputable section
open Set Filter MeasureTheory Bundle Manifold
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSourceHasItsActualTwelveCoordinateZeroReadout
universe u

def ExpectedOriginalASDSourceHasItsActualTwelveCoordinateZeroReadout : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    let P := ASDGeometry.Complement G
    let E := S.bundle
    let J := S.adjoint
    let g := S.metricData.metric
    let μ := S.measure
    let A := S.reference
    let D := S.nativeAdjoint
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∃ sourceIndex : CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12,
      let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 μ
      ∀ (k : ℕ) (SX : Submodule ℝ (ASDLinearization.SourceSpace μ k)),
        (SX : Set (ASDLinearization.SourceSpace μ k)) = ASDLinearization.SourceSet E J S.atlas g μ A D k →
        ∃ value : SX →L[ℝ] H,
          (∀ x : SX, (fun q : P => value x q) =ᵐ[μ] fun q =>
            (WithLp.toLp 2 (fun j : Fin 12 =>
              (((x : ASDLinearization.SourceSpace μ k) 0) q) (sourceIndex.symm j)) :
              EuclideanSpace ℝ (Fin 12))) ∧
          (∀ x y : SX, value x = value y ↔
            (x : ASDLinearization.SourceSpace μ k) 0 = (y : ASDLinearization.SourceSpace μ k) 0) ∧
          (∀ x : SX, ‖value x‖ = ‖(x : ASDLinearization.SourceSpace μ k) 0‖) ∧
          (Function.Injective value ↔ ASDDomains.ZeroJetFaithfulGoal E J S.atlas g μ A.val.val D 1 k)


open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.ProofExecution20261113.AdjointModelIdentification

private abbrev NativeSourceIndex :=
  CovariantSobolev.JetIndex (n := 4) (r := ASDDomains.coefficientDimension) 1 0

/-- The coefficient rank of the actual adjoint model, via its public identification. -/
private theorem actual_source_coefficient_dimension : ASDDomains.coefficientDimension = 3 := by
  calc
    ASDDomains.coefficientDimension = Module.finrank ℝ SU2HilbertTrace.HilbertSU2 :=
      modelIdentification.val.toLinearEquiv.finrank_eq
    _ = Module.finrank ℝ (ℝ × ℂ) := (WithLp.linearEquiv 2 ℝ (ℝ × ℂ)).finrank_eq
    _ = 3 := by simp [Module.finrank_prod, Complex.finrank_real_complex]

/-- Use one order on the original tangent-slot and fiber-coefficient pairs for every k. -/
private def actual_source_index : NativeSourceIndex ≃ Fin 12 :=
  Fintype.equivFinOfCardEq (by
    change Fintype.card ((Fin 1 → Fin 4) × Fin ASDDomains.coefficientDimension) = 12
    simp [Fintype.card_prod, actual_source_coefficient_dimension])

/-- Applying one isometric equivalence to each point of an L² representative
gives an isometric equivalence on the same measure, with the pointwise inverse. -/
private def lift_isometry_to_L2 {P U V : Type*} [MeasurableSpace P]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure P) (L : U ≃ₗᵢ[ℝ] V) : Lp U 2 μ ≃ₗᵢ[ℝ] Lp V 2 μ := by
  let forward := L.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ
  let backward := L.symm.toLinearIsometry.toContinuousLinearMap.compLpL 2 μ
  have hf (x : Lp U 2 μ) : forward x =ᵐ[μ] fun q => L (x q) :=
    L.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL x
  have hb (y : Lp V 2 μ) : backward y =ᵐ[μ] fun q => L.symm (y q) :=
    L.symm.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL y
  refine {
    toLinearEquiv := { forward.toLinearMap with
      invFun := backward
      left_inv := ?_
      right_inv := ?_ }
    norm_map' := ?_ }
  · intro x
    apply Lp.ext
    filter_upwards [hb (forward x), hf x] with q hback hfor
    exact hback.trans ((congrArg L.symm hfor).trans (L.symm_apply_apply _))
  · intro y
    apply Lp.ext
    filter_upwards [hf (backward y), hb y] with q hfor hback
    exact hfor.trans ((congrArg L hback).trans (L.apply_symm_apply _))
  · intro x
    have hnorm : ∀ᵐ q ∂μ, ‖forward x q‖ = ‖x q‖ :=
      (hf x).mono fun q hq => (congrArg norm hq).trans (L.norm_map (x q))
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (hnorm.mono fun _ h => h.ge))

/-- The same 0th jet in ordinary twelve coordinates, at every finite Sobolev order. -/
theorem the_original_asd_source_has_its_actual_twelve_coordinate_zero_readout :
    ExpectedOriginalASDSourceHasItsActualTwelveCoordinateZeroReadout.{u} := by
  intro K disk ν omega S
  let G := S.completion
  let P := ASDGeometry.Complement G
  let E := S.bundle
  let J := S.adjoint
  let g := S.metricData.metric
  let μ := S.measure
  let A := S.reference
  let D := S.nativeAdjoint
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  let _ : MeasurableSpace (ASDGeometry.Complement G) := borel _
  let index := actual_source_index
  let point := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ index
  let recode := lift_isometry_to_L2 μ point
  refine ⟨index, ?_⟩
  intro H k SX hSX
  let projection : ASDLinearization.SourceSpace μ k →L[ℝ]
      Lp (EuclideanSpace ℝ NativeSourceIndex) 2 μ :=
    PiLp.proj 2 (𝕜 := ℝ)
      (fun j : Fin (k + 1) =>
        Lp (CovariantSobolev.JetValue (n := 4) (r := ASDDomains.coefficientDimension) 1 j.val) 2 μ) 0
  let value : SX →L[ℝ] H :=
    recode.toLinearIsometry.toContinuousLinearMap.comp (projection.comp SX.subtypeL)
  have atZero (x : SX) : value x = recode ((x : ASDLinearization.SourceSpace μ k) 0) := rfl
  have eqZero (x y : SX) : value x = value y ↔
      (x : ASDLinearization.SourceSpace μ k) 0 = (y : ASDLinearization.SourceSpace μ k) 0 := by
    rw [atZero, atZero, recode.injective.eq_iff]
  refine ⟨value, ?_, eqZero, fun x => (congrArg norm (atZero x)).trans (recode.norm_map _), ?_⟩
  · intro x
    rw [atZero x]
    exact point.toLinearIsometry.toContinuousLinearMap.coeFn_compLpL
      ((x : ASDLinearization.SourceSpace μ k) 0)
  · have hcarrier : (SX : Set (ASDLinearization.SourceSpace μ k)) =
        ASDDomains.SobolevJetSet E J S.atlas g μ A.val.val D 1 k := hSX
    let same : SX ≃ ASDDomains.Sobolev E J S.atlas g μ A.val.val D 1 k :=
      Set.equivOfEq hcarrier
    unfold ASDDomains.ZeroJetFaithfulGoal
    constructor
    · intro h x y hxy
      apply same.symm.injective
      exact h ((eqZero (same.symm x) (same.symm y)).mpr hxy)
    · intro h x y hxy
      apply same.injective
      exact h ((eqZero x y).mp hxy)

end KnotHolonomy.ProofExecution20261113.OriginalASDSourceHasItsActualTwelveCoordinateZeroReadout
