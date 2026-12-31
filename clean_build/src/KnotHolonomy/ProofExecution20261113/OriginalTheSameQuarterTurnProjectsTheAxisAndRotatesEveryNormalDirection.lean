import KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCircleAlreadyDeterminesEveryHighAxisAndNormalRead

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix MatrixOrder InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 16384
set_option synthInstance.maxHeartbeats 900000
set_option maxHeartbeats 23000000
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm
open scoped Bundle
open OriginalASDPhysicalSmallGaugeAndCoulombSlice

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameQuarterTurnProjectsTheAxisAndRotatesEveryNormalDirection

universe u

private theorem squareNorm (w : ℂ) (hw : ‖w‖ = 1) :
    w.re ^ 2 + w.im ^ 2 = 1 := by
  have h : w * star w = 1 := by
    rw [Complex.star_def, Complex.mul_conj', hw]
    all_goals norm_num
  have hr := congrArg Complex.re h
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at hr
  linarith

private theorem weightTwo {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (w : ℂ) (hw : ‖w‖ = 1) (x y z : X) :
    (w.re ^ 2 - w.re * w.im) • x +
      (w.im ^ 2 - w.re * w.im) • y + (2 * w.re * w.im) • z =
    x - (1/2:ℝ) • (x - y) + (w*w).re • ((1/2:ℝ) • (x - y)) +
      (w*w).im • ((1/2:ℝ) • (z - (x + y - z))) := by
  have hn := squareNorm w hw
  rw [Complex.mul_re, Complex.mul_im]
  have h : w.im ^ 2 = 1 - w.re ^ 2 := by linarith
  rw [h, ← pow_two w.im, h]
  all_goals module

private theorem quarterIdentities {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (R : X →L[ℝ] X) (h4 : ∀ x, R (R (R (R x))) = x) :
    let P := (1/2:ℝ) • (ContinuousLinearMap.id ℝ X - R.comp R)
    let J := R.comp P
    (∀ x, P (P x) = P x) ∧
    (∀ x, P (J x) = J x) ∧
    (∀ x, J (P x) = J x) ∧
    (∀ x, J (J x) = -P x) ∧
    (∀ x, P x = 0 ↔ R (R x) = x) := by
  intro P J
  have hp (x : X) : P x = (1/2:ℝ) • (x - R (R x)) := rfl
  have hj (x : X) : J x = R (P x) := rfl
  have hneg (x : X) : R (R (P x)) = -P x := by
    rw [hp, map_smul, map_sub, map_smul, map_sub, h4]
    all_goals module
  have hpp (x : X) : P (P x) = P x := by
    rw [hp (P x), hneg]
    all_goals module
  have hpj (x : X) : P (J x) = J x := by
    rw [hp (J x), hj, hneg, map_neg]
    all_goals module
  refine ⟨hpp, hpj, ?_, ?_, ?_⟩
  · intro x
    rw [hj, hpp, hj]
  · intro x
    rw [hj (J x), hpj, hj, hneg]
  · intro x
    rw [hp, smul_eq_zero, sub_eq_zero]
    rw [or_iff_right (by norm_num : (1/2:ℝ) ≠ 0)]
    exact eq_comm

theorem the_same_quarter_turn_projects_the_axis_and_rotates_every_normal_direction :
    ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let Tan := TangentSpace (𝓡 4) (M := P)
    S.EndWeightConditions (fun _ => True) →
    ∀ (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m →
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m)
      (readAh : Ah → ASDAdjoint.CovariantTensor E 1),
    (∀ x, (encAh x).val = x.val) →
    (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m φ (encAh x) (readAh x)) →
    ∀ (δ : ℂ → S.Gauge) (ρ : ℂ → Ah →L[ℝ] Ah),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ x, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (readAh (ρ w x) q ![v]) s =
          (δ w).val.1.map q
            (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((δ w).val.1.map q).symm s)))) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
    let R₁ := ρ w₀
    let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ Ah - R₁.comp R₁)
    let J₁ := R₁.comp P₁
    (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
    (∀ x, P₁ (P₁ x) = P₁ x) ∧
    (∀ x, P₁ (J₁ x) = J₁ x) ∧
    (∀ x, J₁ (P₁ x) = J₁ x) ∧
    (∀ x, J₁ (J₁ x) = -P₁ x) ∧
    (∀ x, P₁ x = 0 ↔
      ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
          (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) ∧
    ∀ w : ℂ, ‖w‖ = 1 → ∀ x,
      ρ w x = x - P₁ x + (w*w).re • P₁ x + (w*w).im • J₁ x := by
  classical
  intro K disk ν omega S hGeom G P μ E g m φ Dref Aref Tan hWeight
    n L e pr J hAct Ah hX encAh readAh hEnc hReal δ ρ hδ hPhysical hMul w₀ R₁ P₁ J₁
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  let _ : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
  let _ : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
  let _ : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
  let _ : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
  let _ : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
  let _ : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
  let _ : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  let _ : MeasurableSpace P := borel P
  obtain ⟨hw₀, hsq, hminus, haxis, hpoly⟩ :=
    @KnotHolonomy.ProofExecution20261113.OriginalOnePhysicalCircleAlreadyDeterminesEveryHighAxisAndNormalRead.one_physical_circle_already_determines_every_high_axis_and_normal_read
      K disk ν omega S hGeom hWeight n L e J hAct Ah hX encAh readAh hEnc hReal δ ρ hδ hPhysical
  change w₀ * w₀ = Complex.I at hsq
  have hprod (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (x : Ah) :
      ρ (z*w) x = ρ z (ρ w x) :=
    hMul ⟨z, by
      change z ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right]
      exact hz⟩ ⟨w, by
      change w ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right]
      exact hw⟩ x
  have h2 (x : Ah) : R₁ (R₁ x) = ρ Complex.I x := by
    have h := hprod w₀ w₀ hw₀ hw₀ x
    rw [hsq] at h
    exact h.symm
  have h4 (x : Ah) : R₁ (R₁ (R₁ (R₁ x))) = x := by
    rw [h2, h2, ← hprod Complex.I Complex.I Complex.norm_I Complex.norm_I,
      Complex.I_mul_I, hminus]
  obtain ⟨hpp, hpj, hjp, hjj, hzero⟩ := quarterIdentities R₁ h4
  refine ⟨h4, hpp, hpj, hjp, hjj, ?_, ?_⟩
  · intro x
    change (1/2:ℝ) • (x - R₁ (R₁ x)) = 0 ↔ _
    refine (hzero x).trans ?_
    rw [h2]
    exact haxis x
  have h3 (x : Ah) : R₁ (R₁ (R₁ x)) = x + ρ Complex.I x - R₁ x := by
    let a := (Real.sqrt 2)⁻¹
    have ha : a * a = 1 / 2 := by
      have hn := squareNorm w₀ hw₀
      change a ^ 2 + a ^ 2 = 1 at hn
      linarith
    have hre : (w₀ * Complex.I).re = -a := by
      rw [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
    have him : (w₀ * Complex.I).im = a := by
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
    have hu : ‖w₀ * Complex.I‖ = 1 := by rw [norm_mul, hw₀, Complex.norm_I, one_mul]
    rw [h2 x]
    change ρ w₀ (ρ Complex.I x) = x + ρ Complex.I x - ρ w₀ x
    rw [← hprod w₀ Complex.I hw₀ Complex.norm_I, hpoly _ hu, hre, him]
    erw [show (-a) ^ 2 - -a * a = 1 by nlinarith,
        show a ^ 2 - -a * a = 1 by nlinarith,
        show 2 * -a * a = -1 by nlinarith, one_smul, one_smul, neg_one_smul]
    all_goals exact (sub_eq_add_neg _ _).symm
  intro w hw x
  have hp : P₁ x = (1/2:ℝ) • (x - ρ Complex.I x) := by
    change (1/2:ℝ) • (x - R₁ (R₁ x)) = _
    rw [h2]
  have hj : J₁ x = (1/2:ℝ) • (R₁ x - (x + ρ Complex.I x - R₁ x)) := by
    change R₁ ((1/2:ℝ) • (x - R₁ (R₁ x))) = _
    rw [map_smul, map_sub, h3]
  rw [hpoly w hw, hp, hj]
  exact weightTwo w hw x (ρ Complex.I x) (R₁ x)

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega), S.GeometryConditions →
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q
    letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q
    letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q
    letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
      fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q
    letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q
    letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
      fun q => ASDAdjoint.fiberCompleteSpace S.bundle q
    letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    letI : MeasurableSpace P := borel P
    let μ : Measure P := S.measure
    let E := S.bundle
    let g := S.metricData.metric
    let m := S.order
    let φ := S.weight
    let Dref := S.nativeAdjoint
    let Aref := S.reference
    let Tan := TangentSpace (𝓡 4) (M := P)
    S.EndWeightConditions (fun _ => True) →
    ∀ (n : ASDSectors.IntegerClass disk)
      (L : ASDSectors.LineSector.{u} disk G (fun p => -n p))
      (e : ASDSectors.SplitBundleIso G L.toFramedLine E),
    let pr := fun (q : Completion.Ambient disk) (w : E.AmbientFiber q) =>
      e.val q (((e.val q).symm w).1, 0)
    ∀ J : ASDAdjoint.CovariantTensor E 0,
    (∀ (q : P) (w : E.Fiber q), ASDAdjoint.AdjointFiber.toEnd _ (J q 0) w =
        Complex.I • ((2 : ℂ) • (show E.Fiber q from pr q.val w) - w)) →
    ∀ Ah : Submodule ℝ (ASDLinearization.SourceSpace μ m),
    (Ah : Set _) = ASDLinearization.SourceSet E S.adjoint S.atlas g μ Aref Dref m →
    ∀ (encAh : Ah ≃ₜ ASDDomains.Sobolev E S.adjoint S.atlas g μ Aref.val.val Dref 1 m)
      (readAh : Ah → ASDAdjoint.CovariantTensor E 1),
    (∀ x, (encAh x).val = x.val) →
    (∀ x, ASDDomains.PhysicalRealization E S.adjoint S.atlas g μ Aref.val.val Dref 1 m φ (encAh x) (readAh x)) →
    ∀ (δ : ℂ → S.Gauge) (ρ : ℂ → Ah →L[ℝ] Ah),
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ (q : P) (s : E.Fiber q), (δ w).val.1.map q s =
        w.re • s + w.im • ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) →
    (∀ w : ℂ, ‖w‖ = 1 →
      (∀ x, ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (readAh (ρ w x) q ![v]) s =
          (δ w).val.1.map q
            (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) (((δ w).val.1.map q).symm s)))) →
    (∀ w v : Circle, ∀ x, ρ (w * v : Circle) x = ρ w (ρ v x)) →
    let w₀ : ℂ := ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹⟩
    let R₁ := ρ w₀
    let P₁ := (1/2:ℝ) • (ContinuousLinearMap.id ℝ Ah - R₁.comp R₁)
    let J₁ := R₁.comp P₁
    (∀ x, R₁ (R₁ (R₁ (R₁ x))) = x) ∧
    (∀ x, P₁ (P₁ x) = P₁ x) ∧
    (∀ x, P₁ (J₁ x) = J₁ x) ∧
    (∀ x, J₁ (P₁ x) = J₁ x) ∧
    (∀ x, J₁ (J₁ x) = -P₁ x) ∧
    (∀ x, P₁ x = 0 ↔
      ∀ᵐ q ∂μ, ∀ (v : Tan q) (s : E.Fiber q),
        ASDAdjoint.AdjointFiber.toEnd _ (J q 0)
          (ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v]) s) =
        ASDAdjoint.AdjointFiber.toEnd _ (readAh x q ![v])
          (ASDAdjoint.AdjointFiber.toEnd _ (J q 0) s)) ∧
    ∀ w : ℂ, ‖w‖ = 1 → ∀ x,
      ρ w x = x - P₁ x + (w*w).re • P₁ x + (w*w).im • J₁ x := the_same_quarter_turn_projects_the_axis_and_rotates_every_normal_direction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSameQuarterTurnProjectsTheAxisAndRotatesEveryNormalDirection
