import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
import KnotHolonomy.ProofExecution20261113.OriginalASDFullCoverCovariantJetsAreTheirSameFiniteCoordinateOperators

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open KnotHolonomy.ProofExecution20261113
namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualHessianDifferenceUsesItsSmoothRealCoordinateCoefficients

universe u

private abbrev X4 := Model 4
private abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

private theorem fderiv_through_fixed_clm {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) {f : X4 → F} {x : X4}
    (h : DifferentiableAt ℝ f x) (v : X4) :
    fderiv ℝ (fun z => L (f z)) x v = L (fderiv ℝ f x v) := by
  exact congrArg (fun m : X4 →L[ℝ] G => m v) ((L.hasFDerivAt.comp x h.hasFDerivAt).fderiv)

private theorem det_smooth {U : Set X4} {G : X4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U) :
    ContDiffOn ℝ ∞ (fun x => Matrix.det (G x)) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro p _
  exact contDiffOn_const.mul (contDiffOn_prod (fun i _ => h (p i) i))

private theorem inverse_entry_smooth {U : Set X4} {G : X4 → Mat4}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) U)
    (hG : ∀ x ∈ U, Matrix.det (G x) ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (G x)⁻¹ i j) U := by
  have hAdj : ContDiffOn ℝ ∞ (fun x => (Matrix.adjugate (G x)) i j) U := by
    simp only [Matrix.adjugate_apply]
    apply det_smooth
    intro a c
    by_cases ha : a = j
    · subst a
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne ha]
      exact h a c
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact ((det_smooth h).inv hG).mul hAdj


set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
theorem the_same_original_hessian_difference_is_the_literal_real_coordinate_formula_with_smooth_fixed_coefficients :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI := S.adjoint.fiberBundle;
  letI := S.adjoint.vectorBundle;
  letI := S.adjoint.smoothBundle;
  letI : ∀ q : P, NormedAddCommGroup (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.normedFiber S.bundle q;
  letI : ∀ q : P, InnerProductSpace ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.hermitianFiber S.bundle q;
  letI : ∀ q : P, NormedSpace ℝ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.realNormedFiber S.bundle q;
  letI : ∀ q : P, IsScalarTower ℝ ℂ (S.bundle.Fiber q) :=
    fun q => ASDSectors.FramedSU2Bundle.scalarTower S.bundle q;
  letI : ∀ q : P, FiniteDimensional ℂ (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberFiniteDimensional S.bundle q;
  letI : ∀ q : P, CompleteSpace (S.bundle.Fiber q) :=
    fun q => ASDAdjoint.fiberCompleteSpace S.bundle q;
  letI : ∀ q : P, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, InnerProductSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (InnerProductSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : ∀ q : P, NormedSpace ℝ (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedSpace ℝ (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)));
  letI : MeasurableSpace P := borel P;
  let E := S.bundle;
  let J := S.adjoint;
  let g := S.metricData.metric;
  let Aref := S.reference.val.val;
  let Dref := S.nativeAdjoint;
  let ad := ASDAdjoint.AdjointModel;
  S.GeometryConditions →
  ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight →
  ∀ s : Completion.Surface disk,
    let C := S.atlas.charts s;
    let U := ASDGeometry.uniformizingSource G ν C.chart;
    let V := Model 4;
    let O := ASDAdjoint.OffAxisSource (G := G) ν C.chart;
    let pc := fun z : O => ASDAdjoint.coverPoint ν C.chart z;
    let Mat := Matrix (Fin 4) (Fin 4) ℝ;
    let dir := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
    let I := ContinuousLinearMap.id ℝ ad;
    ∃ (B : V → V →L[ℝ] ad →L[ℝ] ad) (gc : SmoothMetric (n := 4) V),
      ASDAdjoint.CoverConnectionCondition E C J Aref Dref B ∧
      (∀ z : O, ∀ v w : V,
        gc.tensor z.val ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm v)
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm w) =
        g.tensor (pc z) (ASDAdjoint.coverTangent ν C.chart z v)
          (ASDAdjoint.coverTangent ν C.chart z w)) ∧
      let gram := fun x : V => (fun i j : Fin 4 =>
        gc.tensor x ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir i))
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm (dir j)) : Mat);
      let Γ := fun (i j k : Fin 4) (x : V) =>
        (originalCoverChristoffelLinear gc x (dir i) (dir j)).ofLp k;
      (ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, Matrix.PosDef (gram x))) ∧
      ∀ (w : V → ℝ), ContDiffOn ℝ ∞ w U → (∀ x ∈ U, 0 < w x) →
        (∀ z : O, w z.val = S.weight (pc z)) →
      let Bφ := fun (i : Fin 4) (x : V) =>
        B x (dir i) + ((w x)⁻¹ * fderiv ℝ w x (dir i)) • I;
      let d := Module.finrank ℝ ad;
      let F := EuclideanSpace ℝ (Fin d);
      let e : ad ≃ₗᵢ[ℝ] F := (stdOrthonormalBasis ℝ ad).repr;
      let ginv := fun (i j : Fin 4) (x : V) => (@Inv.inv Mat Matrix.inv (gram x)) i j;
      let BF := fun (i : Fin 4) (x : V) =>
        e.toContinuousLinearMap.comp ((Bφ i x).comp e.symm.toContinuousLinearMap);
      (∀ i j, ContDiffOn ℝ ∞ (ginv i j) U) ∧
      (∀ i j k, ContDiffOn ℝ ∞ (Γ i j k) U) ∧
      (∀ i, ContDiffOn ℝ ∞ (BF i) U) ∧
      ∃ H : F →L[ℝ] F →L[ℝ] F,
        (∀ a b : ad, H (e a) (e b) = e (originalModelCommutatorBilinear a b)) ∧
        ∀ (aRef : ASDAdjoint.CovariantTensor E 1)
          (DA : ASDAdjoint.NativeAdjointConnection E J (ASDAdjoint.addToConnection E Aref aRef))
          (_model : ASDAdjoint.ModelIdentification),
          ∃ α : Fin 4 → V → ad,
            (∀ i, ContDiffOn ℝ ∞ (α i) O) ∧
            (∀ i (z : O), α i z.val = C.fiberIsometry z
              (aRef (pc z) (fun _ => ASDAdjoint.coverTangent ν C.chart z (dir i)))) ∧
            let αF := fun (i : Fin 4) (x : V) => e (α i x);
            let diff := fun (i : Fin 4) (v : V → F) (x : V) => fderiv ℝ v x (dir i);
            let lowerF := fun (θ : V → ad) (x : V) =>
              let θF := e ∘ θ;
              -(∑ i : Fin 4, ∑ j : Fin 4, (ginv i j x) •
                (H (αF i x) (diff j θF x) + H (αF j x) (diff i θF x) +
                  H (diff i (αF j) x) (θF x) + BF i x (H (αF j x) (θF x)) +
                  H (αF i x) (BF j x (θF x)) + H (αF i x) (H (αF j x) (θF x)) -
                  ∑ k : Fin 4, (Γ i j k x) • H (αF k x) (θF x)));
            ∀ (T : ASDAdjoint.CovariantTensor E 0), CovariantSobolev.SmoothTensor ad T →
              ∀ (θ : V → ad), ContDiffOn ℝ ∞ θ U →
                (∀ z : O, θ z.val = C.fiberIsometry z (T (pc z) 0)) →
                ∀ z : O,
                  let weighted := fun q : P => S.weight q • T q;
                  let a := (scalarNativeDeltaCore E J g (ASDAdjoint.addToConnection E Aref aRef) DA weighted)
                    (pc z) 0;
                  let b := (scalarNativeDeltaCore E J g Aref Dref weighted) (pc z) 0;
                  e (C.fiberIsometry z (((S.weight (pc z))⁻¹) • (a-b))) = lowerF θ z.val
 := by
  classical
  intro K disk ν omega S G P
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
  intro E J g Aref Dref ad hS hWeight s C U V O pc Mat dir I
  obtain ⟨B,gc,hB,hg,hValues⟩ :=
    OriginalASDActualWeightedConnectionDifferenceHasItsFirstOrderFullCoverFormula.the_same_native_scalar_connection_difference_is_the_literal_first_order_cover_expression
      S hS hWeight s
  refine ⟨B,gc,hB,hg,?_⟩
  intro gram Γ
  have hGram : ContDiffOn ℝ ∞ gram U ∧ (∀ x ∈ U, Matrix.PosDef (gram x)) := hValues.1
  refine ⟨hGram,?_⟩
  intro w hw hwpos hwread Bφ d F e ginv BF
  have hU : IsOpen U := C.uniformizing_open
  have hOff : IsOpen O := C.offAxis_open
  have hG (i j : Fin 4) : ContDiffOn ℝ ∞ (fun x => gram x i j) U :=
    contDiffOn_pi.mp (contDiffOn_pi.mp hGram.1 i) j
  have hInv (i j : Fin 4) : ContDiffOn ℝ ∞ (ginv i j) U :=
    inverse_entry_smooth hG
      (fun x hx => isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hGram.2 x hx).isUnit)) i j
  have hΓ (i j k : Fin 4) : ContDiffOn ℝ ∞ (Γ i j k) U :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) k).contDiff.comp_contDiffOn
      ((((original_cover_christoffel_linear_smooth gc).contDiffOn.clm_apply contDiffOn_const).clm_apply contDiffOn_const))
  let forward : ad →L[ℝ] F := e.toContinuousLinearMap
  let backward : F →L[ℝ] ad := e.symm.toContinuousLinearMap
  let conjugate : (ad →L[ℝ] ad) →L[ℝ] (F →L[ℝ] F) :=
    ((ContinuousLinearMap.compL ℝ F ad F) forward).comp
      ((ContinuousLinearMap.compL ℝ F ad ad).flip backward)
  have hConj (M : ad →L[ℝ] ad) (v : ad) : e (M v) = conjugate M (e v) := by
    change e (M v) = e (M (e.symm (e v)))
    rw [e.symm_apply_apply]
  have hBF_eq (i : Fin 4) : BF i = conjugate ∘ Bφ i := rfl
  have hBφ (i : Fin 4) : ContDiffOn ℝ ∞ (Bφ i) U := by
    have hBdir : ContDiffOn ℝ ∞ (fun x => B x (dir i)) U :=
      hB.1.clm_apply contDiffOn_const
    have hDerivative : ContDiffOn ℝ ∞ (fun x => fderiv ℝ w x (dir i)) U :=
      (hw.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    exact hBdir.add (((hw.inv (fun x hx => (hwpos x hx).ne')).mul hDerivative).smul contDiffOn_const)
  have hBF (i : Fin 4) : ContDiffOn ℝ ∞ (BF i) U := by
    rw [hBF_eq]
    exact conjugate.contDiff.comp_contDiffOn (hBφ i)
  let H : F →L[ℝ] F →L[ℝ] F :=
    conjugate.comp (originalModelCommutatorBilinear.comp backward)
  have hH (a b : ad) : H (e a) (e b) = e (originalModelCommutatorBilinear a b) := by
    change e (originalModelCommutatorBilinear (e.symm (e a)) (e.symm (e b))) = _
    rw [e.symm_apply_apply,e.symm_apply_apply]
  have hBracket (a b : ad) : e (originalModelCommutatorBilinear a b) = H (e a) (e b) :=
    (hH a b).symm
  have hBMap (i : Fin 4) (x : V) (v : ad) : e (Bφ i x v) = BF i x (e v) :=
    hConj (Bφ i x) v
  refine ⟨hInv, hΓ, hBF, H, hH, ?_⟩
  intro aRef DA model
  obtain ⟨α,hα,hαread,hOld⟩ := hValues.2 w hw hwpos hwread aRef DA model
  refine ⟨α,hα,hαread,?_⟩
  intro αF diff lowerF T hT θ hθ hθread z weighted a b
  have hOldAt := hOld T hT θ hθ hθread z
  let x := z.val
  have hxU : x ∈ U := z.property.1
  have hxO : x ∈ O := z.property
  have hθD : DifferentiableAt ℝ θ x :=
    ((hθ x hxU).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have hαD (i : Fin 4) : DifferentiableAt ℝ (α i) x :=
    (((hα i) x hxO).contDiffAt (hOff.mem_nhds hxO)).differentiableAt (by simp)
  have hθF (i : Fin 4) : e (fderiv ℝ θ x (dir i)) = fderiv ℝ (e ∘ θ) x (dir i) :=
    (fderiv_through_fixed_clm forward hθD (dir i)).symm
  have hαF (i j : Fin 4) : e (fderiv ℝ (α j) x (dir i)) = fderiv ℝ (αF j) x (dir i) :=
    (fderiv_through_fixed_clm forward (hαD j) (dir i)).symm
  have hBracketD (i j : Fin 4) :
      fderiv ℝ (fun y => originalModelCommutatorBilinear (α j y)) x (dir i) =
        originalModelCommutatorBilinear (fderiv ℝ (α j) x (dir i)) :=
    fderiv_through_fixed_clm originalModelCommutatorBilinear (hαD j) (dir i)
  have hMapNeg (v : ad) : e (-v) = -e v := map_neg forward v
  have hMapAdd (v v' : ad) : e (v + v') = e v + e v' := map_add forward v v'
  have hMapSub (v v' : ad) : e (v - v') = e v - e v' := map_sub forward v v'
  have hMapSmul (c : ℝ) (v : ad) : e (c • v) = c • e v := forward.map_smul c v
  have hMapSum (v : Fin 4 → ad) : e (∑ i, v i) = ∑ i, e (v i) :=
    map_sum forward v Finset.univ
  let leftTerm (i j : Fin 4) : ad :=
    originalModelCommutatorBilinear (α i x) (fderiv ℝ θ x (dir j)) +
    originalModelCommutatorBilinear (α j x) (fderiv ℝ θ x (dir i)) +
    originalModelCommutatorBilinear (fderiv ℝ (α j) x (dir i)) (θ x) +
    Bφ i x (originalModelCommutatorBilinear (α j x) (θ x)) +
    originalModelCommutatorBilinear (α i x) (Bφ j x (θ x)) +
    originalModelCommutatorBilinear (α i x) (originalModelCommutatorBilinear (α j x) (θ x)) -
    ∑ k : Fin 4, Γ i j k x • originalModelCommutatorBilinear (α k x) (θ x)
  let rightTerm (i j : Fin 4) : F :=
    H (αF i x) (diff j (e ∘ θ) x) + H (αF j x) (diff i (e ∘ θ) x) +
    H (diff i (αF j) x) (e (θ x)) + BF i x (H (αF j x) (e (θ x))) +
    H (αF i x) (BF j x (e (θ x))) + H (αF i x) (H (αF j x) (e (θ x))) -
    ∑ k : Fin 4, Γ i j k x • H (αF k x) (e (θ x))
  have hTerm (i j : Fin 4) : e (leftTerm i j) = rightTerm i j := by
    dsimp only [leftTerm, rightTerm, diff]
    simp only [hMapAdd, hMapSub, hMapSmul, hMapSum, hBracket, hBMap, hθF, hαF]
    all_goals rfl
  let oldTerm (i j : Fin 4) : ad :=
    originalModelCommutatorBilinear (α i x) (fderiv ℝ θ x (dir j)) +
    originalModelCommutatorBilinear (α j x) (fderiv ℝ θ x (dir i)) +
      (fderiv ℝ (fun y => originalModelCommutatorBilinear (α j y)) x (dir i) +
        (Bφ i x).comp (originalModelCommutatorBilinear (α j x)) +
        (originalModelCommutatorBilinear (α i x)).comp (Bφ j x) +
        (originalModelCommutatorBilinear (α i x)).comp (originalModelCommutatorBilinear (α j x)) -
        ∑ k : Fin 4, Γ i j k x • originalModelCommutatorBilinear (α k x)) (θ x)
  have hOldTerm (i j : Fin 4) : oldTerm i j = leftTerm i j := by
    dsimp only [oldTerm, leftTerm]
    rw [hBracketD i j]
    have evaluate (A₁ A₂ A₃ A₄ : ad →L[ℝ] ad) (tail : Fin 4 → ad →L[ℝ] ad)
        (u₁ u₂ v : ad) :
        u₁ + u₂ + (A₁ + A₂ + A₃ + A₄ - ∑ k, tail k) v =
          u₁ + u₂ + A₁ v + A₂ v + A₃ v + A₄ v - ∑ k, tail k v := by
      simp only [add_apply, sub_apply, sum_apply]
      abel
    exact evaluate (originalModelCommutatorBilinear (fderiv ℝ (α j) x (dir i)))
      ((Bφ i x).comp (originalModelCommutatorBilinear (α j x)))
      ((originalModelCommutatorBilinear (α i x)).comp (Bφ j x))
      ((originalModelCommutatorBilinear (α i x)).comp (originalModelCommutatorBilinear (α j x)))
      (fun k => Γ i j k x • originalModelCommutatorBilinear (α k x))
      (originalModelCommutatorBilinear (α i x) (fderiv ℝ θ x (dir j)))
      (originalModelCommutatorBilinear (α j x) (fderiv ℝ θ x (dir i))) (θ x)
  change e (C.fiberIsometry z (((S.weight (pc z))⁻¹) • (a-b))) = lowerF θ x
  rw [hOldAt]
  change e (-(∑ i : Fin 4, ∑ j : Fin 4, ginv i j x • oldTerm i j)) =
    -(∑ i : Fin 4, ∑ j : Fin 4, ginv i j x • rightTerm i j)
  simp only [hOldTerm, hMapNeg, hMapSum, hMapSmul, hTerm]

end KnotHolonomy.ProofExecution20261113.OriginalASDActualHessianDifferenceUsesItsSmoothRealCoordinateCoefficients
