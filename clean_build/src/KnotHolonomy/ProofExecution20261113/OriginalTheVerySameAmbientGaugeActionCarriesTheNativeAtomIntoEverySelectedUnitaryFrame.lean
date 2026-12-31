import KnotHolonomy.ProofExecution20261113.OriginalTheActualBasedInteriorAtomConvergesInTheSameAlignedDeterminantFrame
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
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
open OriginalTheActualBasedInteriorAtomConvergesInTheSameAlignedDeterminantFrame

namespace KnotHolonomy.ProofExecution20261113.OriginalTheVerySameAmbientGaugeActionCarriesTheNativeAtomIntoEverySelectedUnitaryFrame

universe u

private theorem model_operator_on_vectors
    (D : ASDAdjoint.AdjointModel) :
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    op (ASDAdjoint.modelMatrix D) = ASDAdjoint.AdjointFiber.toEnd SU2Model D := by
  intro op
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
  intro j
  apply WithLp.ofLp_injective 2
  funext i
  change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
    (ASDAdjoint.modelMatrix D) (EuclideanSpace.basisFun (Fin 2) ℂ j)).ofLp i =
      ASDAdjoint.modelMatrix D i j
  rw [Matrix.ofLp_toEuclideanCLM, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
    Matrix.mulVec_single_one]
  rfl

private theorem transition_for_both_readings
    {W : Type u} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (R B : W ≃ₗᵢ[ℂ] SU2Model)
    (op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model)) :
    ∃ C Cinv : Matrix2,
      C * Cinv = 1 ∧
      ∀ (M N : Matrix2) (F : W → W),
        (∀ w, op M (R w) = R (F w)) →
        (∀ w, op N (B w) = B (F w)) →
        N * C = C * M := by
  let e := R.symm.trans B
  let C := op.symm e.toContinuousLinearEquiv.toContinuousLinearMap
  let Cinv := op.symm e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hc : op C = e.toContinuousLinearEquiv.toContinuousLinearMap :=
    op.apply_symm_apply _
  have hi : op Cinv = e.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
    op.apply_symm_apply _
  have forward (x : SU2Model) : op C x = e x := by
    rw [hc]; rfl
  have backward (x : SU2Model) : op Cinv x = e.symm x := by
    rw [hi]; rfl
  have frame (w : W) : op C (R w) = B w := by
    rw [forward]
    change B (R.symm (R w)) = B w
    rw [R.symm_apply_apply]
  have hcancel : C * Cinv = 1 := by
    apply op.injective
    rw [map_mul, map_one]
    apply ContinuousLinearMap.ext
    intro x
    change op C (op Cinv x) = x
    rw [forward, backward, e.apply_symm_apply]
  refine ⟨C, Cinv, hcancel, ?_⟩
  intro M N F hR hB
  apply op.injective
  rw [map_mul, map_mul]
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := R.surjective x
  change op N (op C (R w)) = op C (op M (R w))
  calc
    op N (op C (R w)) = op N (B w) := congrArg (op N) (frame w)
    _ = B (F w) := hB w
    _ = op C (R (F w)) := (frame (F w)).symm
    _ = op C (op M (R w)) := congrArg (op C) (hR w).symm

private theorem aligned_product_in_new_frame
    (C Cinv M N : Matrix2) (g Q : SU2)
    (hcancel : C * Cinv = 1)
    (hg : (Q : Matrix2) * C = C * (g : Matrix2))
    (hM : N * C = C * M) :
    (Q : Matrix2) * N * star (Q : Matrix2) =
      C * ((g : Matrix2) * M * ((g⁻¹ : SU2) : Matrix2)) * Cinv := by
  have gr : (g : Matrix2) * ((g⁻¹ : SU2) : Matrix2) = 1 := by
    change ((g * g⁻¹ : SU2) : Matrix2) = 1
    simp
  have qr : (Q : Matrix2) * star (Q : Matrix2) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp Q.property).1
  have ql : ((Q⁻¹ : SU2) : Matrix2) * (Q : Matrix2) = 1 := by
    change ((Q⁻¹ * Q : SU2) : Matrix2) = 1
    simp
  have qinv : star (Q : Matrix2) = ((Q⁻¹ : SU2) : Matrix2) := by
    calc
      star (Q : Matrix2) =
          (((Q⁻¹ : SU2) : Matrix2) * (Q : Matrix2)) * star (Q : Matrix2) := by
        rw [ql, one_mul]
      _ = _ := by rw [mul_assoc, qr, mul_one]
  have inverse_action :
      star (Q : Matrix2) * C = C * ((g⁻¹ : SU2) : Matrix2) := by
    calc
      star (Q : Matrix2) * C =
          ((Q⁻¹ : SU2) : Matrix2) * C * ((g : Matrix2) * ((g⁻¹ : SU2) : Matrix2)) := by
        rw [gr, mul_one, qinv]
      _ = ((Q⁻¹ : SU2) : Matrix2) * (C * (g : Matrix2)) * ((g⁻¹ : SU2) : Matrix2) := by
        simp only [mul_assoc]
      _ = _ := by rw [← hg, ← mul_assoc, ql, one_mul]
  have product_action :
      (Q : Matrix2) * N * star (Q : Matrix2) * C =
        C * ((g : Matrix2) * M * ((g⁻¹ : SU2) : Matrix2)) := by
    calc
      (Q : Matrix2) * N * star (Q : Matrix2) * C =
          (Q : Matrix2) * N * (star (Q : Matrix2) * C) := mul_assoc _ _ _
      _ = (Q : Matrix2) * (N * C) * ((g⁻¹ : SU2) : Matrix2) := by
        rw [inverse_action]
        simp only [mul_assoc]
      _ = ((Q : Matrix2) * C) * M * ((g⁻¹ : SU2) : Matrix2) := by
        rw [hM, ← mul_assoc]
      _ = _ := by rw [hg]; simp only [mul_assoc]
  calc
    (Q : Matrix2) * N * star (Q : Matrix2) =
        (Q : Matrix2) * N * star (Q : Matrix2) * (C * Cinv) := by
      rw [hcancel, mul_one]
    _ = _ := by rw [← mul_assoc, product_action]

private theorem transport_cauchy_through_fixed_frame
    (C Cinv : Matrix2) (z : ℕ → Matrix2) (hz : CauchySeq z) :
    CauchySeq (fun n => C * z n * Cinv) := by
  let L : Matrix2 →ₗ[ℝ] Matrix2 :=
    { toFun := fun M => C * M * Cinv
      map_add' := by
        intro M N
        change C * (M + N) * Cinv = C * M * Cinv + C * N * Cinv
        rw [mul_add, add_mul]
      map_smul' := by
        intro r M
        change C * (r • M) * Cinv = r • (C * M * Cinv)
        rw [mul_smul_comm, smul_mul_assoc] }
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hz
  have hL : Continuous L := L.toContinuousLinearMap.continuous
  have ht : Tendsto (fun n => L (z n)) atTop (𝓝 (L a)) :=
    (hL.tendsto a).comp ha
  exact ht.cauchySeq

private theorem restricted_operator_on_fiber
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S) (q : P S)
    (t : ASDAdjoint.Fiber S.bundle q) :
    let R := restrictedFrame S.bundle X.frameChart q
    let U := normalizedActualAdjointFrame S.bundle X.frameChart q
    let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
    ∀ w, op (ASDAdjoint.modelMatrix (U t)) (R w) =
      R (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) t w) := by
  intro R U op w
  have hU : ASDAdjoint.AdjointFiber.toEnd SU2Model (U t) =
      ASDAdjoint.conjugateInFrame S.bundle q R t :=
    congrFun (AdjointUnitaryConjugation.adjointConjugation_full_value S.bundle q R) t
  have hread : op (ASDAdjoint.modelMatrix (U t)) =
      ASDAdjoint.AdjointFiber.toEnd SU2Model (U t) :=
    model_operator_on_vectors (U t)
  rw [hread, hU]
  change R (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) t
    (R.symm (R w))) = _
  rw [R.symm_apply_apply]

theorem the_actual_atom_is_cauchy_for_every_chart_reading_of_the_same_pointwise_bundle_action :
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
      let R := restrictedFrame E X.frameChart q
      let op : Matrix2 ≃⋆ₐ[ℂ] (SU2Model →L[ℂ] SU2Model) := Matrix.toEuclideanCLM
      ∀ (B : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (f : ℕ → E.Fiber q ≃L[ℂ] E.Fiber q)
        (Q : ℕ → SU2) (D : ℕ → ASDAdjoint.AdjointModel),
        (∀ n w, op (g n q) (R w) = R (f n w)) →
        (∀ n w, op (Q n) (B w) = B (f n w)) →
        (∀ n w, ASDAdjoint.AdjointFiber.toEnd SU2Model (D n) (B w) =
          B (ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (T n q v) w)) →
        CauchySeq (fun n => (Q n : Matrix2) * ASDAdjoint.modelMatrix (D n) *
          star (Q n : Matrix2)) := by
  intro Knot disk ν omega S X A T g
  let := S.completion.ambientCharts
  let := S.completion.ambientManifold
  intro E c Y loop I₀ U hRead C hD hC q v R op B f Q D hg hQ hDread
  let M := fun n => ASDAdjoint.modelMatrix (U q (T n q v))
  let N := fun n => ASDAdjoint.modelMatrix (D n)
  let z := fun n => (g n q : Matrix2) * M n * ((g n q)⁻¹ : SU2)
  have hz : CauchySeq z :=
    the_original_native_intertwining_along_the_cut_columns_gives_cauchy_equivariant_two_form_readings
      S X A T g hRead C hD hC q v
  obtain ⟨J, Jinv, hcancel, hchange⟩ :=
    transition_for_both_readings R B op
  have hGauge (n : ℕ) :
      (Q n : Matrix2) * J = J * (g n q : Matrix2) :=
    hchange (g n q) (Q n) (fun w => f n w) (hg n) (hQ n)
  let F := fun n => ASDAdjoint.AdjointFiber.toEnd (E.Fiber q) (T n q v)
  have hR (n : ℕ) (w : E.Fiber q) :
      op (M n) (R w) = R (F n w) :=
    restricted_operator_on_fiber S X q (T n q v) w
  have hB (n : ℕ) (w : E.Fiber q) :
      op (N n) (B w) = B (F n w) := by
    have hread : op (N n) = ASDAdjoint.AdjointFiber.toEnd SU2Model (D n) :=
      model_operator_on_vectors (D n)
    rw [hread]
    exact hDread n w
  have hTensor (n : ℕ) : N n * J = J * M n :=
    hchange (M n) (N n) (fun w => F n w) (hR n) (hB n)
  have hSeq :
      (fun n => (Q n : Matrix2) * ASDAdjoint.modelMatrix (D n) *
        star (Q n : Matrix2)) =
      (fun n => J * z n * Jinv) := by
    funext n
    exact aligned_product_in_new_frame J Jinv (M n) (N n) (g n q) (Q n)
      hcancel (hGauge n) (hTensor n)
  rw [hSeq]
  exact transport_cauchy_through_fixed_frame J Jinv z hz

end KnotHolonomy.ProofExecution20261113.OriginalTheVerySameAmbientGaugeActionCarriesTheNativeAtomIntoEverySelectedUnitaryFrame
