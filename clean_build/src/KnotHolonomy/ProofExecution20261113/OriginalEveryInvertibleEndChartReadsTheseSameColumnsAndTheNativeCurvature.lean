import KnotHolonomy.ProofExecution20261113.OriginalOnePointColumnIdentifiesTheFullNativeEndConnection
import KnotHolonomy.ProofExecution20261113.OriginalNormalizedEndGermReadsItsNativeCartanCurvature

noncomputable section

open Set Filter Function Manifold Bundle Matrix ContinuousLinearMap
open scoped Topology Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotComplement (Complement)
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.ProofExecution20261113
open B2853NativeDeterminantFrame

attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 95000000
set_option maxRecDepth 32000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 2200000

open OriginalOnePointColumnIdentifiesTheFullNativeEndConnection
open private restrictedFrame complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open private endSlice endMatrix from
  KnotHolonomy.ProofExecution20261113.OriginalASDPerturbedCoreHasItsActualEndRestrictions
open private cut_curvature_in_invertible_chart smooth_gauge_curvature_germ from
  KnotHolonomy.ProofExecution20261113.OriginalNormalizedEndGermReadsItsNativeCartanCurvature

namespace KnotHolonomy.ProofExecution20261113.OriginalEveryInvertibleEndChartReadsTheseSameColumnsAndTheNativeCurvature

universe u

/-- The physical coefficient is chosen before the invertible parametrization.
Its pullback germ and the native two-form act in the same end frame. -/
theorem every_invertible_end_chart_reads_these_same_columns_and_the_native_curvature :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    S.GeometryConditions →
    let G := S.completion
    let E := S.bundle
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let U := {q : P | ∃ r : Completion.PositiveTime,
      ∃ x : Complement (ASDGeometry.endKnot (K := Knot) side), q = endSlice G side r x}
    ∃ C : ASDConfiguration.SmoothSU2Connection E → ∀ p : P, TangentSpace (𝓡 4) p → Matrix2,
      (∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection E),
        A.val.val = CobordismPerturbations.coreConnection S α →
        ∀ (p : UnitS3 × Completion.PositiveTime)
          (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
          1 < p.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel p,
          let q := ASDGeometry.endPoint S.completion side p hp
          let V := ASDGeometry.endVector S.completion side p hp v
          C A q V =
            (S.boundary side).val (ASDGeometry.endBoundaryPoint S.completion side p hp)
              (ASDGeometry.endSpatialVector S.completion side p hp v) +
            endMatrix E side p hp (α.val.val q ![V])) ∧
      ∀ (A : ASDConfiguration.SmoothSU2Connection E) (F : ASDClosedGraph.TwoForm E),
        ASDClosedGraph.CurvatureRepresents E A.val.val F →
        let I := 𝓘(ℝ, Model 4)
        ∀ (φ : Model 4 → P) (O : Set (Model 4)),
          IsOpen O → ContMDiffOn I (𝓡 4) ∞ φ O → MapsTo φ O U →
          (∀ y ∈ O, (mfderiv I (𝓡 4) φ y).IsInvertible) →
          ∀ z ∈ O, ∃ A₁ : Model 4 → Model 4 →L[ℝ] Matrix2,
            ContDiffAt ℝ ∞ A₁ z ∧
            (∀ᶠ y in 𝓝 z, ∀ v, A₁ y v = C A (φ y) (mfderiv I (𝓡 4) φ y v)) ∧
            ∀ (v w : Model 4) (s : E.Fiber (φ z)),
              op (matrixFormCurvature A₁ z v w) (ASDReference.endCoefficient E side (φ z) s) =
                ASDReference.endCoefficient E side (φ z)
                  (ASDAdjoint.AdjointFiber.toEnd _
                    (F (φ z) ![mfderiv I (𝓡 4) φ z v, mfderiv I (𝓡 4) φ z w]) s) := by
  classical
  intro Knot disk ν omega S side hG G E P
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro op U
  obtain ⟨D,C,hcut,hD,hC,hpoint⟩ :=
    one_point_column_identifies_the_full_native_end_connection S side hG
  refine ⟨C,hpoint,?_⟩
  intro A F hF I φ O hO hφon hInto hInv z hz
  let V := fun y => mfderiv I (𝓡 4) φ y
  obtain ⟨a,χ,ha,hcols,hχ⟩ := hcut (φ z)
  let W := complementFrameDomain E a ∩ interior {q : P | χ q = 1}
  let J := O ∩ φ ⁻¹' W
  have hW : IsOpen W := (complementFrameDomain_open E a).inter isOpen_interior
  have hJ : IsOpen J := hφon.continuousOn.isOpen_inter_preimage hO hW
  have hzJ : z ∈ J := ⟨hz,ha,mem_interior_iff_mem_nhds.mpr hχ⟩
  have hφ (y : Model 4) (hy : y ∈ J) : ContMDiffAt I (𝓡 4) ∞ φ y :=
    (hφon y hy.1).contMDiffAt (hO.mem_nhds hy.1)
  have hPlateau (y : Model 4) (hy : y ∈ J) :
      χ =ᶠ[𝓝 (φ y)] (fun _ => 1) := mem_interior_iff_mem_nhds.mp hy.2.2
  have hDAt (y : Model 4) (hy : y ∈ J) :=
    (hD (φ y) (hInto hy.1) a).2.2 hy.2.1
  let g (y : Model 4) : SU2 :=
    if hg : D a (φ y) ∈ SU2 then ⟨D a (φ y),hg⟩ else 1
  have hg (y : Model 4) (hy : y ∈ J) : (g y : Matrix2) = D a (φ y) := by
    simp only [g, dite_eq_left (hD (φ y) (hInto hy.1) a).1]
  have hge (y : Model 4) (hy : y ∈ J) :
      (fun x => (g x : Matrix2)) =ᶠ[𝓝 y] D a ∘ φ :=
    Filter.Eventually.mono (show ∀ᶠ x in 𝓝 y, x ∈ J from hJ.mem_nhds hy) (fun x hx => hg x hx)
  have hgs (y : Model 4) (hy : y ∈ J) : ContDiffAt ℝ ∞ (fun x => (g x : Matrix2)) y :=
    (contMDiffAt_iff_contDiffAt.mp ((hDAt y hy).comp y (hφ y hy))).congr_of_eventuallyEq (hge y hy)
  have hStar (y : Model 4) (hy : y ∈ J) :
      (((g y)⁻¹ : SU2) : Matrix2) = star (D a (φ y)) := by
    change star (g y : Matrix2) = _
    rw [hg y hy]
  let T := coordinatePullback (𝓡 4) (cutColumnMatrix E a χ A) φ
  let B := gaugeTransformForm T g
  have hNative := cut_curvature_in_invertible_chart E A F hF a χ hcols φ J hJ
    (hφon.mono inter_subset_left) (fun y hy => ⟨hy.2.1,hPlateau y hy⟩)
    (fun y hy => hInv y hy.1)
  have hGauge := smooth_gauge_curvature_germ T g J hJ (fun y hy => (hNative y hy).1) hgs z hzJ
  refine ⟨B,hGauge.1,?_,?_⟩
  · filter_upwards [hJ.mem_nhds hzJ] with y hy
    intro v
    have hder : fderiv ℝ (D a ∘ φ) y v = mvfderiv (𝓡 4) (D a) (φ y) (V y v) := by
      have he := mvfderiv_comp_apply y ((hDAt y hy).mdifferentiableAt (by simp))
        ((hφ y hy).mdifferentiableAt (by simp)) v
      rw [mvfderiv_eq_fderiv] at he
      exact he
    change gaugeTransformForm T g y v = _
    rw [gaugeTransformForm_apply, hg y hy, hStar y hy, (hge y hy).fderiv_eq, hder,
      hC (φ y) (hInto hy.1) a χ ⟨hy.2.1,hcols,hPlateau y hy⟩ A]
    rw [sub_mul]
    rfl
  intro v w s
  have hRead := (hD (φ z) (hInto hz) a).2.1
  have hCov := hGauge.2 v w
  rw [hStar z hzJ, hg z hzJ] at hCov
  let D₀ := D a (φ z)
  have hInvD : star D₀ * D₀ = 1 := Unitary.star_mul_self_of_mem (hD (φ z) (hInto hz) a).1.1
  have hCancel (x : SU2Model) : op (star D₀) (op D₀ x) = x := by
    calc
      op (star D₀) (op D₀ x) = op (star D₀ * D₀) x := by rw [map_mul]; rfl
      _ = x := by rw [hInvD, map_one]; rfl
  have hNativeRow := (hNative z hzJ).2 v w s
  rw [hCov, ← hRead s, map_mul, map_mul]
  change op D₀ (op (matrixFormCurvature T z v w)
    (op (star D₀) (op D₀ (restrictedFrame E a (φ z) s)))) = _
  rw [hCancel, hNativeRow]
  exact hRead _

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (side : Bool),
    S.GeometryConditions →
    let G := S.completion
    let E := S.bundle
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    let U := {q : P | ∃ r : Completion.PositiveTime,
      ∃ x : Complement (ASDGeometry.endKnot (K := Knot) side), q = endSlice G side r x}
    ∃ C : ASDConfiguration.SmoothSU2Connection E → ∀ p : P, TangentSpace (𝓡 4) p → Matrix2,
      (∀ (α : CobordismPerturbations.ConnectionCore S)
        (A : ASDConfiguration.SmoothSU2Connection E),
        A.val.val = CobordismPerturbations.coreConnection S α →
        ∀ (p : UnitS3 × Completion.PositiveTime)
          (hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk)),
          1 < p.2.val →
          ∀ v : TangentSpace Completion.ambientEndModel p,
          let q := ASDGeometry.endPoint S.completion side p hp
          let V := ASDGeometry.endVector S.completion side p hp v
          C A q V =
            (S.boundary side).val (ASDGeometry.endBoundaryPoint S.completion side p hp)
              (ASDGeometry.endSpatialVector S.completion side p hp v) +
            endMatrix E side p hp (α.val.val q ![V])) ∧
      ∀ (A : ASDConfiguration.SmoothSU2Connection E) (F : ASDClosedGraph.TwoForm E),
        ASDClosedGraph.CurvatureRepresents E A.val.val F →
        let I := 𝓘(ℝ, Model 4)
        ∀ (φ : Model 4 → P) (O : Set (Model 4)),
          IsOpen O → ContMDiffOn I (𝓡 4) ∞ φ O → MapsTo φ O U →
          (∀ y ∈ O, (mfderiv I (𝓡 4) φ y).IsInvertible) →
          ∀ z ∈ O, ∃ A₁ : Model 4 → Model 4 →L[ℝ] Matrix2,
            ContDiffAt ℝ ∞ A₁ z ∧
            (∀ᶠ y in 𝓝 z, ∀ v, A₁ y v = C A (φ y) (mfderiv I (𝓡 4) φ y v)) ∧
            ∀ (v w : Model 4) (s : E.Fiber (φ z)),
              op (matrixFormCurvature A₁ z v w) (ASDReference.endCoefficient E side (φ z) s) =
                ASDReference.endCoefficient E side (φ z)
                  (ASDAdjoint.AdjointFiber.toEnd _
                    (F (φ z) ![mfderiv I (𝓡 4) φ z v, mfderiv I (𝓡 4) φ z w]) s) := every_invertible_end_chart_reads_these_same_columns_and_the_native_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalEveryInvertibleEndChartReadsTheseSameColumnsAndTheNativeCurvature
