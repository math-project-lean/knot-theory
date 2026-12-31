import KnotHolonomy.ProofExecution20261113.OriginalGlobalGeneratorSuppliesTheActualParallelAmbientSU2Connection
import KnotHolonomy.ProofExecution20261113.OriginalGlobalGeneratorSuppliesTheActualComplementSU2Connection
import KnotHolonomy.ProofExecution20261113.OriginalTrivialNormalResidueHasItsActualGlobalGenerator
import KnotHolonomy.ProofExecution20261113.OriginalAmbientDiagonalDerivativeHasItsActualScalarCurvature
import KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates

noncomputable section
open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalDiagonalReferenceHasItsActualNormalEquationAndCurvature

universe u

private theorem diagonal_sq (v : SU2Model) :
    let J := fun w : SU2Model =>
      Complex.I • ((2 : ℂ) • (w 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - w)
    J (J v) = -v := by
  intro J
  have hc (w : SU2Model) : J w 0 = Complex.I * w 0 ∧ J w 1 = -Complex.I * w 1 := by
    simp [J, EuclideanSpace.basisFun_apply]
    ring
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [(hc _).1, (hc _).1, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    rfl
  · rw [Subsingleton.elim j 0]
    change J (J v) 1 = -(v 1)
    rw [(hc _).2, (hc _).2, ← mul_assoc, neg_mul_neg, Complex.I_mul_I, neg_one_mul]

private theorem affine_difference {V : Type u} [AddCommGroup V] [Module ℝ V]
    (x y : V) (r s : ℝ) :
    x + (r - s) • y = x + r • y - s • y := by
  rw [sub_smul, add_sub_assoc]

private theorem coordinate_smul {V : Type u}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (P : V ≃L[ℂ] SU2Model) (r : ℝ) (v : V) (i : Fin 2) :
    P (r • v) i = r • P v i := by
  change P.toContinuousLinearMap (r • v) i = r • P.toContinuousLinearMap v i
  rw [ContinuousLinearMap.map_smul_of_tower]
  rfl

theorem diagonal_reference_has_its_actual_normal_equation_and_curvature :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) →
    ∀ (omega : ℝ) (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q : ASDGeometry.Complement G, q.val ∉ R.neighborhood → η q = 0) →
    let a := fun q : ASDGeometry.Complement G =>
      (b q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q
    (∀ (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => a p (X p)) q) →
    let da := fun (X Y : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
        (q : ASDGeometry.Complement G) =>
      mvfderiv (𝓡 4) (fun p => a p (Y p)) q (X q) -
        mvfderiv (𝓡 4) (fun p => a p (X p)) q (Y q) -
        a q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    let Xf := fun (q : ASDGeometry.Complement G) (i : Fin 4) =>
      FiberBundle.extend (Model 4) (ASDGeometry.tangentFrame G q i)
    let f := fun (q : ASDGeometry.Complement G) (i j : Fin 4) => da (Xf q i) (Xf q j) q
    let T : ASDGeometry.Complement G → Matrix (Fin 2) (Fin 2) ℂ :=
      fun q out inp => ASDConfiguration.fiberCoordinates E q
        (H q.val (ASDConfiguration.fiberBasis E q inp)) out
    ∃ Abar : ASDReference.AmbientConnection E,
    ∃ B A : ASDConfiguration.SmoothSU2Connection E,
      R.neighborhood = U ∧ ASDCharacteristicNumbers.ReductionEndCondition E R ∧
      CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
      (∀ σ q v, Abar σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
        b q v • H q (σ q)) ∧
      ASDReference.AmbientSU2Condition E Abar ∧ ASDReference.ParallelReduction E R Abar ∧
      (∀ σ (q : R.neighborhood) v,
        Abar σ q.val v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val v +
          b q.val v • ASDReference.residueAction E R q (σ q.val)) ∧
      (∀ σ q v, C q (Abar σ q v) = mvfderiv (𝓡 4) (fun p => C p (σ p)) q v +
        b q v • J (C q (σ q))) ∧
      (∀ (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) (w : TangentSpace (𝓡 4) q),
        B.val.val σ q w = E.outer.symmL ℂ q.val (mvfderiv (𝓡 4) (Co σ) q w)) ∧
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => B.val.val σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q)) ∧
      ASDClosedGraph.CurvatureRepresents E B.val.val 0 ∧
      (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
        ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
          (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
            TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
              (mfderiv (𝓡 4) (𝓡 4)
                (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) ∧
      (∀ σ q v, A.val.val σ q v = B.val.val σ q v + a q v • (show E.Fiber q from H q.val (σ q))) ∧
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => A.val.val σ y (X y)) q =
          mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q)) ∧
      ASDReference.NormalReferenceEquation E R omega η Abar A ∧
      (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q), (show E.Fiber q from H q.val (H q.val v)) = -v) ∧
      (∀ (σ : ∀ p, E.Fiber p)
          (X Y : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
        ASDConfiguration.curvatureAction E A X Y σ q = da X Y q • (show E.Fiber q from H q.val (σ q))) ∧
      (∀ (q : ASDGeometry.Complement G) (i j : Fin 4),
        ASDConfiguration.curvatureMatrixEntry E A q i j = f q i j • T q) := by
  intro K d G E Co C J H U hU R b hb omega η hη a ha da Xf f T
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  let _ := E.fiberBundle
  let _ := E.realVectorBundle
  let _ := E.complexVectorBundle
  let inc : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  let _ : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) inc
  obtain ⟨Abar, hs, hbar, hsu, hpar, hbarRes, hbarC⟩ :=
    OriginalGlobalGeneratorSuppliesTheActualParallelAmbientSU2Connection.global_generator_supplies_the_actual_parallel_ambient_su2_connection.{u}
      G U hU b hb
  obtain ⟨B, hB, hfield, hflat, hres, A, hA, hcoord⟩ :=
    OriginalGlobalGeneratorSuppliesTheActualComplementSU2Connection.global_generator_supplies_the_actual_complement_su2_connection.{u}
      G U hU a ha
  have hgen :=
    OriginalTrivialNormalResidueHasItsActualGlobalGenerator.trivial_normal_residue_has_its_actual_global_generator.{u}
      G U hU
  obtain ⟨hsmooth, _, _, hinv⟩ :=
    OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates.trivial_outer_frame_gives_the_actual_complement_section_coordinates.{u} G
  have hnormal : ASDReference.NormalReferenceEquation E R omega η Abar A := by
    intro σ hσ q v
    let w := mfderiv (𝓡 4) (𝓡 4)
      (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v
    have ha' : a q v = b q.val w - omega * η q v := rfl
    have hcalc :
        (show E.AmbientFiber q.val from A.val.val (fun p => σ p.val) q v) =
          Abar σ q.val w - (omega * η q v) • H q.val (σ q.val) := by
      refine (hA (fun p => σ p.val) q v).trans ?_
      change (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) +
        a q v • H q.val (σ q.val) = _
      rw [hres σ hσ q v, hbar σ q.val w, ha']
      exact affine_difference _ _ _ _
    refine hcalc.trans ?_
    by_cases hq : q.val ∈ R.neighborhood
    · rw [dite_eq_left hq, hgen.2.2.1 ⟨q.val, hq⟩ (σ q.val)]
    · rw [dite_eq_right hq, hη q hq, zero_apply, mul_zero, zero_smul]
  let V (q : ASDGeometry.Complement G) : SU2Model →L[ℝ] E.Fiber q :=
    (E.outer.symmL ℂ q.val).restrictScalars ℝ
  have hleft (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) :
      V q (Co σ q) = σ q := hinv q (σ q)
  have hsq (q : ASDGeometry.Complement G) (v : E.Fiber q) :
      (show E.Fiber q from H q.val (H q.val v)) = -v := by
    have hcv : C q.val (H q.val v) = J (C q.val v) := hgen.2.2.2.1 q.val v
    have hj : J (J (C q.val v)) = -(C q.val v) := diagonal_sq (C q.val v)
    change V q (J (C q.val (H q.val v))) = -v
    rw [hcv, hj, map_neg]
    exact congrArg Neg.neg (show V q (C q.val v) = v from hinv q v)
  let P : SU2Model →L[ℂ] SU2Model :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  let L : SU2Model →L[ℂ] SU2Model :=
    Complex.I • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ SU2Model)
  let D := fun (s : ASDGeometry.Complement G → SU2Model)
      (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
      (q : ASDGeometry.Complement G) =>
    mvfderiv (𝓡 4) s q (X q) + a q (X q) • J (s q)
  let nablaA := fun (σ : ∀ p, E.Fiber p)
      (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
      (p : ASDGeometry.Complement G) => A.val.val σ p (X p)
  have hD (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) :
      Co (nablaA σ X) = D (Co σ) X := funext (hcoord σ X)
  have hback (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
      (q : ASDGeometry.Complement G) : V q (D (Co σ) X q) = nablaA σ X q := by
    rw [← hD]
    exact hleft _ _
  have haction (σ : ∀ p, E.Fiber p)
      (X Y : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
      (q : ASDGeometry.Complement G)
      (hX : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q)
      (hY : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q)
      (hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q) :
      ASDConfiguration.curvatureAction E A X Y σ q = da X Y q • (show E.Fiber q from H q.val (σ q)) := by
    have hf := (hsmooth σ q).mp hσ
    let Z := _root_.VectorField.mlieBracket (𝓡 4) X Y
    have hcurv : D (D (Co σ) Y) X q - D (D (Co σ) X) Y q - D (Co σ) Z q =
        da X Y q • J (Co σ q) :=
      OriginalAmbientDiagonalDerivativeHasItsActualScalarCurvature.ambient_diagonal_derivative_has_its_actual_scalar_curvature
        (ASDGeometry.Complement G) (L.restrictScalars ℝ) a X Y q (Co σ)
        hX hY hf (ha X q hX) (ha Y q hY)
    have h := congrArg (V q) hcurv
    rw [map_sub, map_sub, map_smul, ← hD σ Y, ← hD σ X,
      hback, hback, hback] at h
    exact h
  refine ⟨Abar, B, A, hgen.1, hgen.2.1, hs, hbar, hsu, hpar, hbarRes, hbarC,
    hB, hfield, hflat, hres, hA, hcoord, hnormal, hsq, haction, ?_⟩
  intro q i j
  have hXf (k : Fin 4) : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun p => (⟨p, Xf q k p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q :=
    FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 4) (Model 4) (ASDGeometry.tangentFrame G q k)
  ext out inp
  let v := ASDConfiguration.fiberBasis E q inp
  let σ := FiberBundle.extend SU2Model v
  have hσ : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q :=
    FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 4) SU2Model v
  have hσq : σ q = v := FiberBundle.extend_apply_self SU2Model v
  change ASDConfiguration.fiberCoordinates E q
    (ASDConfiguration.curvatureAction E A (Xf q i) (Xf q j) σ q) out =
      f q i j • ASDConfiguration.fiberCoordinates E q (H q.val v) out
  rw [haction σ (Xf q i) (Xf q j) q (hXf i) (hXf j) hσ, hσq]
  exact coordinate_smul (ASDConfiguration.fiberCoordinates E q) (f q i j) (H q.val v) out

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) →
    ∀ (omega : ℝ) (η : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ q : ASDGeometry.Complement G, q.val ∉ R.neighborhood → η q = 0) →
    let a := fun q : ASDGeometry.Complement G =>
      (b q.val).comp (mfderiv (𝓡 4) (𝓡 4)
        (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q) - omega • η q
    (∀ (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => a p (X p)) q) →
    let da := fun (X Y : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
        (q : ASDGeometry.Complement G) =>
      mvfderiv (𝓡 4) (fun p => a p (Y p)) q (X q) -
        mvfderiv (𝓡 4) (fun p => a p (X p)) q (Y q) -
        a q (_root_.VectorField.mlieBracket (𝓡 4) X Y q)
    let Xf := fun (q : ASDGeometry.Complement G) (i : Fin 4) =>
      FiberBundle.extend (Model 4) (ASDGeometry.tangentFrame G q i)
    let f := fun (q : ASDGeometry.Complement G) (i j : Fin 4) => da (Xf q i) (Xf q j) q
    let T : ASDGeometry.Complement G → Matrix (Fin 2) (Fin 2) ℂ :=
      fun q out inp => ASDConfiguration.fiberCoordinates E q
        (H q.val (ASDConfiguration.fiberBasis E q inp)) out
    ∃ Abar : ASDReference.AmbientConnection E,
    ∃ B A : ASDConfiguration.SmoothSU2Connection E,
      R.neighborhood = U ∧ ASDCharacteristicNumbers.ReductionEndCondition E R ∧
      CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
      (∀ σ q v, Abar σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
        b q v • H q (σ q)) ∧
      ASDReference.AmbientSU2Condition E Abar ∧ ASDReference.ParallelReduction E R Abar ∧
      (∀ σ (q : R.neighborhood) v,
        Abar σ q.val v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val v +
          b q.val v • ASDReference.residueAction E R q (σ q.val)) ∧
      (∀ σ q v, C q (Abar σ q v) = mvfderiv (𝓡 4) (fun p => C p (σ p)) q v +
        b q v • J (C q (σ q))) ∧
      (∀ (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) (w : TangentSpace (𝓡 4) q),
        B.val.val σ q w = E.outer.symmL ℂ q.val (mvfderiv (𝓡 4) (Co σ) q w)) ∧
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => B.val.val σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q)) ∧
      ASDClosedGraph.CurvatureRepresents E B.val.val 0 ∧
      (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
        ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
          (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
            TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
              (mfderiv (𝓡 4) (𝓡 4)
                (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) ∧
      (∀ σ q v, A.val.val σ q v = B.val.val σ q v + a q v • (show E.Fiber q from H q.val (σ q))) ∧
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => A.val.val σ y (X y)) q =
          mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q)) ∧
      ASDReference.NormalReferenceEquation E R omega η Abar A ∧
      (∀ (q : ASDGeometry.Complement G) (v : E.Fiber q), (show E.Fiber q from H q.val (H q.val v)) = -v) ∧
      (∀ (σ : ∀ p, E.Fiber p)
          (X Y : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
        ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
          (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
        ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
          (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) q →
        ASDConfiguration.curvatureAction E A X Y σ q = da X Y q • (show E.Fiber q from H q.val (σ q))) ∧
      (∀ (q : ASDGeometry.Complement G) (i j : Fin 4),
        ASDConfiguration.curvatureMatrixEntry E A q i j = f q i j • T q) := diagonal_reference_has_its_actual_normal_equation_and_curvature.{u}

end KnotHolonomy.ProofExecution20261113.OriginalDiagonalReferenceHasItsActualNormalEquationAndCurvature
