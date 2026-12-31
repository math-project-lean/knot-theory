import KnotHolonomy.ProofExecution20261113.OriginalUniformGaugeStabilityOfTheEquivariantTestOnActualBasedHolonomyTuples
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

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
open KnotHolonomy.Dots.Development.FlatCorrespondence
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open OriginalUniformGaugeStabilityOfTheEquivariantTestOnActualBasedHolonomyTuples
set_option maxRecDepth 50000
set_option maxHeartbeats 141000000
set_option synthInstance.maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheActualBasedInteriorAtomConvergesInTheSameAlignedDeterminantFrame

universe u

private theorem actual_matrix_linear :
    ∃ L : ASDAdjoint.AdjointModel →L[ℝ] Matrix2,
      ∀ z, L z = ASDAdjoint.modelMatrix z := by
  let R := ASDAdjoint.AdjointFiber.endInclusion SU2Model
  let entry := fun (i j : Fin 2) (A : ASDAdjoint.EndModel) =>
    A (EuclideanSpace.basisFun (Fin 2) ℂ j) i
  let L : ASDAdjoint.AdjointModel →ₗ[ℝ] Matrix2 :=
    { toFun := ASDAdjoint.modelMatrix
      map_add' := by
        intro x y
        funext i j
        exact congrArg (entry i j) (map_add R x y)
      map_smul' := by
        intro r x
        funext i j
        exact congrArg (entry i j) (map_smul R r x) }
  exact ⟨L.toContinuousLinearMap, fun _ => rfl⟩

variable {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}

private theorem cut_coefficient_on_loop
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (χ ψ : P S → ℝ) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let c := extChartAt (𝓡 4) X.baseChart
    let F := plateauMatrix S.bundle X.frameChart χ ψ A
    ∀ (hF : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 4) (P S) => F z.proj z.snd)),
    (∀ q ∈ originalWholeLoopImage S X, χ =ᶠ[𝓝 q] (fun _ => 1)) →
    (∀ q ∈ originalWholeLoopImage S X, ψ q = 1) →
    ∀ (p : ↥(tsupport X.ζ)) (i : Fin X.arity) (t : ℝ),
    t ∈ Icc (0 : ℝ) 1 →
    let γ := fun s => X.Q i (c p.val,s)
    let B := curveCoefficientPath (𝓡 4) F hF γ (X.smoothSlices i (c p.val))
    χ =ᶠ[𝓝 (γ t)] (fun _ => 1) ∧
      matrixTimeExtend B t =
        cutColumnMatrix S.bundle X.frameChart χ A (γ t)
          (realCurveTangent (𝓡 4) γ t) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro c F hF hχ hψ p i t ht γ B
  have hmem : γ t ∈ originalWholeLoopImage S X := by
    exact Set.mem_iUnion.mpr ⟨i, (p.val,t), ⟨p.property,ht⟩, rfl⟩
  refine ⟨hχ _ hmem, ?_⟩
  let s : ↥(Icc (0 : ℝ) 1) := ⟨t, ht⟩
  calc
    matrixTimeExtend B t = B s := matrixTimeExtend_coe B s
    _ = F (γ t) (realCurveTangent (𝓡 4) γ t) :=
      curveCoefficientPath_apply (𝓡 4) F hF γ (X.smoothSlices i (c p.val)) s
    _ = _ := by
      change (ψ (γ t) • cutColumnMatrix S.bundle X.frameChart χ A (γ t))
        (realCurveTangent (𝓡 4) γ t) = _
      rw [hψ _ hmem, one_smul]

private theorem paths_for_fixed_reading
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (T : ASDClosedGraph.TwoForm S.bundle) (g : P S → SU2) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let c := extChartAt (𝓡 4) X.baseChart
    let Y := ↥(tsupport X.ζ)
    let loop := fun (p : Y) i t => X.Q i (c p.val, t)
    let I₀ := Icc (0 : ℝ) 1
    let U := fun q => normalizedActualAdjointFrame E X.frameChart q
    fixedPhysicalAtomRead S X A T →
    ∀ C : Y → Fin X.arity → ℝ → Matrix2,
    (∀ (p : Y) (i : Fin X.arity) (t : ℝ), t ∈ I₀ →
      let q := loop p i t
      let v := realCurveTangent (𝓡 4) (loop p i) t
      ∀ χ : P S → ℝ, (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ j)) →
      χ =ᶠ[𝓝 q] (fun _ => 1) →
      HasDerivWithinAt (fun s => (g (loop p i s) : Matrix2))
        ((g q : Matrix2) * cutColumnMatrix E X.frameChart χ A q v -
          C p i t * (g q : Matrix2)) I₀ t) →
    ∃ (B : Y → Fin X.arity → MatrixTimePath)
      (H : P S → Fin X.arity → SU2)
      (hB : ∀ p i t, B p i t ∈ su2),
      (∀ p : Y, H p.val = fun i => nonflatMatrixHolonomy (B p i) (hB p i)) ∧
      (∀ p i t, t ∈ I₀ →
        HasDerivWithinAt (fun s => (g (loop p i s) : Matrix2))
          ((g (loop p i t) : Matrix2) * matrixTimeExtend (B p i) t -
            C p i t * (g (loop p i t) : Matrix2)) I₀ t) ∧
      T = localBodyAtom S X.ζ X.η (fun q => (U q).symm (X.Φ (H q))) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E c Y loop I₀ U hRead C hD
  obtain ⟨χ, ψ, hLie, hF, hcol, _, hχ, hψ, hT⟩ := hRead
  let F := plateauMatrix E X.frameChart χ ψ A
  let B := fun (p : Y) i =>
    curveCoefficientPath (𝓡 4) F hF (loop p i) (X.smoothSlices i (c p.val))
  let H := fun (q : P S) i =>
    curveHolonomy (𝓡 4) F hLie hF (fun t => X.Q i (c q,t)) (X.smoothSlices i (c q))
  have hB : ∀ p i t, B p i t ∈ su2 := by
    intro p i t
    exact hLie (loop p i t) (realCurveTangent (𝓡 4) (loop p i) t)
  refine ⟨B, H, hB, fun _ => rfl, ?_, hT⟩
  intro p i t ht
  have he : χ =ᶠ[𝓝 (loop p i t)] (fun _ => 1) ∧
      matrixTimeExtend (B p i) t = cutColumnMatrix E X.frameChart χ A
        (loop p i t) (realCurveTangent (𝓡 4) (loop p i) t) :=
    cut_coefficient_on_loop S X A χ ψ hF hχ hψ p i t ht
  rw [he.2]
  exact hD p i t ht χ hcol he.1

private theorem read_weight_in_frame
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S)
    (L : ASDAdjoint.AdjointModel →L[ℝ] Matrix2)
    (hL : ∀ z, L z = ASDAdjoint.modelMatrix z)
    (H : P S → Fin X.arity → SU2) (g : P S → SU2) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let U := fun q => normalizedActualAdjointFrame S.bundle X.frameChart q
    let T := localBodyAtom S X.ζ X.η (fun q => (U q).symm (X.Φ (H q)))
    ∀ (q : P S) (v : Fin 2 → TangentSpace (𝓡 4) q),
      (g q : Matrix2) * ASDAdjoint.modelMatrix (U q (T q v)) * ((g q)⁻¹ : SU2) =
      (X.ζ q * X.η q v) •
        ((g q : Matrix2) * ASDAdjoint.modelMatrix (X.Φ (H q)) * ((g q)⁻¹ : SU2)) := by
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro U T q v
  have hv : U q (T q v) = (X.ζ q * X.η q v) • X.Φ (H q) := by
    simp only [T, localBodyAtom, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smulRight_apply, map_smul,
      LinearIsometryEquiv.apply_symm_apply, smul_smul]
  rw [hv, ← hL, map_smul, hL, Matrix.mul_smul, Matrix.smul_mul]

private theorem weighted_cauchy
    (w : ℝ) (z : ℕ → Matrix2) (hz : CauchySeq z) :
    CauchySeq (fun n => w • z n) := by
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hz
  have ht : Tendsto (fun n => w • z n) atTop (𝓝 (w • a)) :=
    tendsto_const_nhds.smul ha
  exact ht.cauchySeq

theorem the_original_native_intertwining_along_the_cut_columns_gives_cauchy_equivariant_two_form_readings :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega)
    (X : Atom S) (A : ℕ → ASDConfiguration.SmoothSU2Connection S.bundle)
    (T : ℕ → ASDClosedGraph.TwoForm S.bundle)
    (g : ℕ → P S → SU2),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let E := S.bundle
    let c := extChartAt (𝓡 4) X.baseChart
    let Y := ↥(tsupport X.ζ)
    let loop := fun (p : Y) i t => X.Q i (c p.val, t)
    let I₀ := Icc (0 : ℝ) 1
    let U := fun q => normalizedActualAdjointFrame E X.frameChart q
    (∀ n, fixedPhysicalAtomRead S X (A n) (T n)) →
    ∀ C : ℕ → Y → Fin X.arity → ℝ → Matrix2,
    (∀ (n : ℕ) (p : Y) (i : Fin X.arity) (t : ℝ), t ∈ I₀ →
      let q := loop p i t
      let v := realCurveTangent (𝓡 4) (loop p i) t
      ∀ χ : P S → ℝ, (∀ j, ASDConfiguration.SmoothSection E (cutColumn E X.frameChart χ j)) →
      χ =ᶠ[𝓝 q] (fun _ => 1) →
      HasDerivWithinAt (fun s => (g n (loop p i s) : Matrix2))
        ((g n q : Matrix2) * cutColumnMatrix E X.frameChart χ (A n) q v -
          C n p i t * (g n q : Matrix2)) I₀ t) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ p i t, t ∈ I₀ →
      ‖C m p i t - C n p i t‖ < ε) →
    ∀ (q : P S) (v : Fin 2 → TangentSpace (𝓡 4) q),
      CauchySeq (fun n => (g n q : Matrix2) *
        ASDAdjoint.modelMatrix (U q (T n q v)) * ((g n q)⁻¹ : SU2)) := by
  intro Knot₀ disk₀ ν₀ omega₀ S X A T g
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E c Y loop I₀ U hRead C hD hC
  obtain ⟨L, hL⟩ := actual_matrix_linear
  let Φ := fun z => ASDAdjoint.modelMatrix (X.Φ z)
  let Φa := fun z => ASDAdjoint.modelMatrix (X.Φambient z)
  have hΦa : Continuous Φa := by
    have heq : Φa = L ∘ X.Φambient := by
      funext z
      exact (hL _).symm
    rw [heq]
    exact L.continuous.comp X.smoothΦ.continuous
  have ha : ∀ z : Fin X.arity → SU2, Φa (fun i => (z i : Matrix2)) = Φ z := by
    intro z
    exact congrArg ASDAdjoint.modelMatrix (X.stableΦ z)
  have he : ∀ (u : SU2) z,
      Φ (fun i => u * z i * u⁻¹) = (u : Matrix2) * Φ z * (u⁻¹ : SU2) :=
    X.equivariantΦ
  choose B H hB hHol hDiff hT using fun n =>
    paths_for_fixed_reading S X (A n) (T n) (g n) (hRead n) (C n) (hD n)
  let base := fun n (p : Y) => g n p.val
  let G := fun n (p : Y) i t => g n (loop p i t)
  have hEnds : ∀ n p i, G n p i 0 = base n p ∧ G n p i 1 = base n p := by
    intro n p i
    obtain ⟨h₀, h₁⟩ := X.commonBase p.val p.property i
    exact ⟨congrArg (g n) h₀, congrArg (g n) h₁⟩
  have hTransport :=
    the_common_base_gauges_turn_converging_loop_coefficients_into_strongly_cauchy_actual_equivariant_tests
      Y X.arity Φ Φa B hB base G C hΦa ha he hEnds hDiff hC
  let z := fun (q : P S) n =>
    (g n q : Matrix2) * Φ (H n q) * ((g n q)⁻¹ : SU2)
  have hAt : ∀ p : Y, CauchySeq (z p.val) := by
    intro p
    let b := fun n i => nonflatMatrixHolonomy (B n p i) (hB n p i)
    have hz : z p.val = fun n =>
        (base n p : Matrix2) * Φ (b n) * ((base n p)⁻¹ : SU2) := by
      funext n
      change (base n p : Matrix2) * Φ (H n p.val) * ((base n p)⁻¹ : SU2) = _
      rw [hHol n p]
    rw [hz]
    exact hTransport.2 p
  intro q v
  let w := X.ζ q * X.η q v
  have hEq :
      (fun n => (g n q : Matrix2) *
        ASDAdjoint.modelMatrix (U q (T n q v)) * ((g n q)⁻¹ : SU2)) =
      (fun n => w • z q n) := by
    funext n
    rw [hT n]
    exact read_weight_in_frame S X L hL (H n) (g n) q v
  rw [hEq]
  by_cases hq : q ∈ tsupport X.ζ
  · exact weighted_cauchy w (z q) (hAt ⟨q,hq⟩)
  · have hw : w = 0 := by
      unfold w
      rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]
    simp only [hw, zero_smul]
    exact cauchySeq_const (0 : Matrix2)

end KnotHolonomy.ProofExecution20261113.OriginalTheActualBasedInteriorAtomConvergesInTheSameAlignedDeterminantFrame
